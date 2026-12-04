"""Check the archived Lean 4.35 proof of central lifting and the conditional WNU reduction."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha256(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check_names(path, targets):
    names = {0: ""}
    axioms = set()
    found = set()
    with path.open("rb") as stream:
        for line in stream:
            if line.startswith(b'{"in":'):
                item = json.loads(line)
                part = item.get("str") or item["num"]
                component = part["str"] if "str" in part else str(part["i"])
                prefix = names[part["pre"]]
                names[item["in"]] = prefix + "." + component if prefix else component
            elif line.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(line)["axiom"]["name"]])
            elif line.startswith(b'{"thm":'):
                name = names[json.loads(line)["thm"]["name"]]
                if name in targets:
                    found.add(name)
    require(axioms == ALLOWED, f"Unexpected exported axioms: {axioms}")
    require(found == targets, f"Missing theorem bodies: {targets - found}")


def checked_output(cmd, env, success):
    p = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    require(p.returncode == 0 and success in p.stdout.splitlines(),
            f"{Path(cmd[0]).name} failed: {p.stdout[-2000:]}")
    print(success, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs-only", action="store_true", help="Verify the archived file and all source hashes.")
    pinned = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin"
    parser.add_argument("--bin-dir", type=Path, default=pinned if pinned.is_dir() else None)
    args = parser.parse_args()
    receipt = json.loads((HERE / "verification.json").read_text())
    for name, expected in receipt["sources_sha256"].items():
        path = PROJECT / name
        require(path.is_file() and sha256(path) == expected, f"Source mismatch: {name}")
    for name, expected in receipt["transcripts_sha256"].items():
        require(sha256(HERE / name) == expected, f"Transcript mismatch: {name}")
    proof = HERE / "question13-linked.ndjson.gz"
    require(sha256(proof) == receipt["gzip_sha256"], "Compressed proof checksum mismatch")
    print(f"Matched the compressed export and {len(receipt['sources_sha256'])} proof sources.", flush=True)
    if args.inputs_only:
        return
    bin_dir = args.bin_dir
    if bin_dir is None:
        exe = shutil.which("leanchecker")
        require(exe, "Specify --bin-dir for Lean 4.35.0.")
        bin_dir = Path(exe).resolve().parent
    bin_dir = bin_dir.resolve()
    env = dict(os.environ, PATH=str(bin_dir) + os.pathsep + os.environ.get("PATH", ""))
    ver = subprocess.check_output([bin_dir / "lean", "--version"], env=env, text=True)
    require("version 4.35.0," in ver or "version 4.35.0 " in ver, f"Unexpected toolchain: {ver}")
    with tempfile.TemporaryDirectory(prefix="question13-check-") as tmp:
        raw = Path(tmp) / "linked.ndjson"
        with gzip.open(proof, "rb") as source, raw.open("wb") as output:
            shutil.copyfileobj(source, output, 1 << 20)
        require(sha256(raw) == receipt["export_sha256"], "Uncompressed proof checksum mismatch")
        check_names(raw, set(receipt["targets"]))
        checked_output([bin_dir / "leanchecker", "--from-export", raw], env,
                       "Lean default kernel accepts the solution")
        settings = {"export_file_path": str(raw), "permitted_axioms": sorted(ALLOWED),
                    "unpermitted_axiom_hard_error": True, "nat_extension": True,
                    "string_extension": True, "pp_to_stdout": True, "print_success_message": True,
                    "num_threads": 2}
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps(settings))
        checked_output([bin_dir / "nanoda_bin", config], env,
                       f"Checked {receipt['declarations']} declarations with no errors")


if __name__ == "__main__":
    main()
