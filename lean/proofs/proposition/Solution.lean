-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour

open D5.S3.Combinatorics.FundamentalBijection

private theorem foataWord_eq {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    MaoTable4Row3.foataWord p = List.ofFn (fun i => MaoFoatic.foataForward p i) := by
  have hmax :
      (Finset.univ.filter fun x => ∀ y, p.SameCycle x y → y ≤ x) =
        Finset.univ.filter (MaoFoatic.IsCycleMax p) := by
    ext x
    simp [MaoFoatic.IsCycleMax]
  have hword : MaoTable4Row3.foataWord p = MaoFoatic.canonicalWord p := by
    unfold MaoTable4Row3.foataWord MaoFoatic.canonicalWord MaoFoatic.cycleMaxima
    rw [hmax]
    rfl
  rw [hword]
  apply List.ext_getElem
  · simp [MaoFoatic.length_canonicalWord]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

private theorem foataWord_injective {n : ℕ} :
    Function.Injective (@MaoTable4Row3.foataWord n) := by
  intro p q h
  rw [foataWord_eq, foataWord_eq, List.ofFn_inj] at h
  exact MaoFoatic.foata.injective (Equiv.ext (congrFun h))

private theorem rotationWord_eq {n : ℕ} (w : Equiv.Perm (Fin (n + 1))) :
    (List.ofFn (fun i => w i)).reverse.map Fin.rev =
      List.ofFn (fun i => MaoFoaticTableFour.rotation w i) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    change (w _).rev = (w (Fin.rev _)).rev
    apply congrArg (fun j => (w j).rev)
    apply Fin.ext
    simp [Fin.val_rev]

private theorem rotationComplement_eq {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    MaoTable4Row3.rotationComplement p =
      MaoFoaticTableFour.foatic MaoFoaticTableFour.rotation MaoFoatic.complement p := by
  let u := MaoFoatic.foataInverse (MaoFoaticTableFour.rotation (MaoFoatic.foataForward p))
  have hword : (MaoTable4Row3.foataWord p).reverse.map Fin.rev = MaoTable4Row3.foataWord u := by
    rw [foataWord_eq p, rotationWord_eq, foataWord_eq u]
    simp [u]
  change (Function.invFun MaoTable4Row3.foataWord
    ((MaoTable4Row3.foataWord p).reverse.map Fin.rev)).trans Fin.revPerm = _
  rw [hword, Function.leftInverse_invFun foataWord_injective u]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n p
  rw [rotationComplement_eq]
  exact MaoFoaticTableFour.table4_row3 p
