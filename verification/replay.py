"""Replay the standalone Lean export using Lean and nanoda; no Mathlib checkout is needed."""
import argparse
import gzip
import hashlib
import json
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPORT_SHA256 = "617ec4abb7202e0fd7df097fa13f0b76563a7c23e8b3754d38984e4d0946087f"
AXIOMS = {("propext",), ("Classical", "choice"), ("Quot", "sound")}
THEOREMS = {
    ("CosetCSP", "AllGroups", name)
    for name in ("image_all_kernels", "noncentralInstance", "allFiniteGroups", "decides")
}


def inspect_export(path):
    names = {0: ()}
    axioms = set()
    theorems = set()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if line.startswith(b'{"in":'):
                record = json.loads(line)
                kind = "str" if "str" in record else "num"
                part = record[kind]
                component = part["str"] if kind == "str" else part["i"]
                names[record["in"]] = names[part["pre"]] + (component,)
            elif line.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(line)["axiom"]["name"]])
            elif line.startswith(b'{"thm":'):
                name = names[json.loads(line)["thm"]["name"]]
                if name in THEOREMS:
                    theorems.add(name)
    if digest.hexdigest() != EXPORT_SHA256 or axioms != AXIOMS or theorems != THEOREMS:
        raise ValueError("Export digest, axiom names or requested declarations differ from the receipt.")


def check(command, expected):
    result = subprocess.run(command, check=True, capture_output=True, text=True)
    if expected not in result.stdout:
        raise RuntimeError(result.stdout + result.stderr)
    print(result.stdout.rstrip())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    local = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin"
    default = local if local.is_dir() else Path(shutil.which("leanchecker") or "leanchecker").parent
    parser.add_argument("--bin-dir", type=Path, default=default)
    parser.add_argument("--show-spec", action="store_true",
                        help="Print the decision theorem and its algorithm definitions from the checked export.")
    args = parser.parse_args()
    tools = args.bin_dir.resolve()
    with tempfile.TemporaryDirectory() as directory:
        export = Path(directory) / "proof.ndjson"
        with gzip.open(HERE / "finite-group-cosets.ndjson.gz", "rb") as source, export.open("wb") as out:
            shutil.copyfileobj(source, out)
        inspect_export(export)
        print("Certificate digest, theorem names and three axiom names match.", flush=True)
        check([tools / "leanchecker", "--from-export", export], "Lean default kernel accepts")
        config = {
            "export_file_path": str(export),
            "permitted_axioms": sorted(".".join(name) for name in AXIOMS),
            "unpermitted_axiom_hard_error": True,
            "num_threads": 2,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
            "pp_to_stdout": True,
        }
        if args.show_spec:
            definitions = [
                "localSol", "restrict", "Assignment", "proj", "Sol", "IsCoset", "Arity", "Weights",
                "IsConsistentFamily.mk", "IsAffineSol.mk", "IsPinned", "IsCohFamily.mk",
                "cohFixpoint", "Accepts",
            ]
            config["pp_declars"] = ["CosetCSP.Instance." + name for name in definitions]
            config["pp_declars"].append("CosetCSP.AllGroups.decides")
            config["pp_options"] = {"proofs": False, "width": 115}
        config_path = Path(directory) / "nanoda.json"
        config_path.write_text(json.dumps(config))
        check([tools / "nanoda_bin", config_path], "Checked 32607 declarations with no errors")


if __name__ == "__main__":
    main()
