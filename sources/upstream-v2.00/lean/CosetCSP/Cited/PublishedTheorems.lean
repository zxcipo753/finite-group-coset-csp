/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Structure

/-!
# Two published theorems, used as named hypotheses in Sections 4 and 5

Neither is proved here and neither is an axiom: each is a statement, and every theorem that needs
one takes it as an explicit hypothesis.

* The odd order theorem of Feit and Thompson (refereed): W. Feit, J. G. Thompson, *Solvability of
  groups of odd order*, Pacific J. Math. 13 (1963), 775-1029. Its theorem, in the words of
  page 775: "All finite groups of odd order are solvable." (Page read 30 November 2026.)
* Schreier's conjecture, a consequence of the classification of the finite simple groups: the outer
  automorphism group of every finite simple group is solvable. Conjectured in O. Schreier, *Über die
  Erweiterung von Gruppen II*, Abh. Math. Sem. Univ. Hamburg 4 (1926). It is known only through the
  classification; no proof independent of the classification is known. A published statement:
  N. P. Byott, *Solubility criteria for Hopf-Galois structures*, New York J. Math. 21 (2015),
  883-903, page 891: "A famous consequence of the classification is the proof of the Schreier
  Conjecture, which asserts that Out(T) is always soluble." (Page read 30 November 2026.)
-/

namespace CosetCSP

/-- The odd order theorem of Feit and Thompson: every finite group of odd order is solvable. -/
def FeitThompson : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G

/-- Schreier's conjecture, a consequence of the classification of the finite simple groups: for
every finite simple group `S`, the outer automorphism group `Out(S) = Aut(S) / Inn(S)` is
solvable. -/
def SchreierConjecture : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    Group.IsSolvable (MulAut S ⧸ (MulAut.conj : S →* MulAut S).range)

end CosetCSP
