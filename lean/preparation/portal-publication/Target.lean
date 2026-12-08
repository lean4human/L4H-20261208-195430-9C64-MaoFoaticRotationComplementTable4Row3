import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Rev

/-- Start each cycle at its maximum, then concatenate the cycles in increasing order
of their maxima. A fixed point contributes its singleton cycle. -/
def MaoTable4Row3.foataWord {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) : List (Fin (n + 1)) :=
  let maxima := (Finset.univ.filter fun x => ∀ y, p.SameCycle x y → y ≤ x).sort (· ≤ ·)
  maxima.flatMap fun x => if p x = x then [x] else p.toList x

/-- The action Q²–C. Reverse and complement the Foata word, invert the Foata map
on that word, and complement the values of the resulting permutation. -/
noncomputable def MaoTable4Row3.rotationComplement {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 1)) :=
  let rotated := (foataWord p).reverse.map Fin.rev
  (Function.invFun foataWord rotated).trans Fin.revPerm

/-- The integer-valued fixed-point indicator. -/
def MaoTable4Row3.fix {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) : ℤ :=
  if p i = i then 1 else 0

/-- The proposed telescoping function, with paper labels 1 and N represented by
0 and Fin.last n. -/
def MaoTable4Row3.potential {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) : ℤ :=
  -fix p (Fin.last n) - (if p (Fin.last n) = 0 then 1 else 0)

/-- Peter Mao, Foatic Homomesy, arXiv:2610.40882v1, Table 4, row 3. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p : Equiv.Perm (Fin (n + 1))),
    MaoTable4Row3.fix p 0 - MaoTable4Row3.fix p (Fin.last n) =
      MaoTable4Row3.potential p - MaoTable4Row3.potential (MaoTable4Row3.rotationComplement p)
