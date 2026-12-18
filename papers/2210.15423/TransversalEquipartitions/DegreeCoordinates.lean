module

public import TopComb.Index.Dihedral.Action
public import TopComb.MassPartition.MomentCurve.Chart
public import TopComb.MassPartition.WkDegree

@[expose] public section

/-! # Orthogonal coordinates for the product degree -/

noncomputable section

open Finset TopComb TopComb.Dihedral TopComb.EquivHopf TopComb.MassPartition
open TopComb.Products TopComb.SphereDegree

namespace TransversalEquipartitions

/-- The product target `U₂ᵐ ⊕ (ℝᵉ)²` with its Euclidean norm. -/
abbrev DegreeTarget (m e : ℕ) :=
  WithLp 2 (testSpace m 2 × EuclideanSpace ℝ (Fin 2 × Fin e))

variable {m e n : ℕ}

def walshEquiv (m : ℕ) : (Fin m → Fin 3 → ℝ) ≃ₗ[ℝ] testSpace m 2 where
  toFun z := ⟨WithLp.toLp 2 (fun p => invW (z p.1) p.2),
    mem_testSpace.mpr fun j => sum_invW (z j)⟩
  invFun u := fun j k => walsh (fun b => u.val (j, b)) (walshSet k)
  left_inv z := funext fun j => funext fun k => walsh_invW (z j) k
  right_inv u := Subtype.ext (by
    ext ⟨j, b⟩
    exact congrFun (invW_walsh (mem_testSpace.mp u.2 j)) b)
  map_add' z w := Subtype.ext (by
    ext ⟨j, b⟩
    simp [invW, mul_add, sum_add_distrib])
  map_smul' c z := Subtype.ext (by
    ext ⟨j, b⟩
    change invW (fun k => c * z j k) b = c * invW (z j) b
    simp only [invW]
    calc
      _ = (1 / 4) * ∑ k : Fin 3, c * (walshSign (∑ i ∈ walshSet k, b i) * z j k) := by
        congr 1
        exact sum_congr rfl fun k _ => by ring
      _ = _ := by rw [← mul_sum]; ring)

def extraEquiv (e : ℕ) : (Fin 2 → Fin e → ℝ) ≃ₗ[ℝ]
    EuclideanSpace ℝ (Fin 2 × Fin e) where
  toFun u := WithLp.toLp 2 (fun p => u p.1 p.2)
  invFun u := fun i j => u (i, j)
  left_inv _ := rfl
  right_inv u := by ext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Invert the Walsh transform in each row and retain the two Euclidean components. -/
def degreeTargetEquiv (m e : ℕ) : Crd m e ≃L[ℝ] DegreeTarget m e :=
  (((walshEquiv m).prodCongr (extraEquiv e)).trans
    (WithLp.linearEquiv 2 ℝ _).symm).toContinuousLinearEquiv

theorem degreeTargetEquiv_apply (z : Crd m e) :
    degreeTargetEquiv m e z = WithLp.toLp 2
      (⟨WithLp.toLp 2 (fun p => invW (z.1 p.1) p.2),
        mem_testSpace.mpr fun j => sum_invW (z.1 j)⟩,
        WithLp.toLp 2 (fun p => z.2 p.1 p.2)) := rfl

theorem degreeTargetEquiv_symm_fst (z : DegreeTarget m e) (l : Fin m) (k : Fin 3) :
    ((degreeTargetEquiv m e).symm z).1 l k =
      walsh (fun b => z.fst.val (l, b)) (walshSet k) := rfl

theorem degreeTargetEquiv_symm_snd (z : DegreeTarget m e) (i : Fin 2) (j : Fin e) :
    ((degreeTargetEquiv m e).symm z).2 i j = z.snd (i, j) := rfl

theorem degreeTargetEquiv_fst_apply (z : Crd m e) (l : Fin m) (b : Fin 2 → ZMod 2) :
    (degreeTargetEquiv m e z).fst.val (l, b) = invW (z.1 l) b := rfl

theorem degreeTargetEquiv_snd_apply (z : Crd m e) (i : Fin 2) (j : Fin e) :
    (degreeTargetEquiv m e z).snd (i, j) = z.2 i j := rfl

theorem degreeTargetEquiv_coordMap {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4Map F G) (x : Pt n) :
    degreeTargetEquiv m e (coordMap F G x) = WithLp.toLp 2
      (⟨WithLp.toLp 2 (fun p => F x p.1 p.2), mem_testSpace.mpr (h.sum_eq_zero x)⟩,
        WithLp.toLp 2 (fun p => G x p.1 p.2)) := by
  apply WithLp.ofLp_injective
  refine Prod.ext (Subtype.ext ?_) rfl
  ext ⟨j, b⟩
  exact congrFun (invW_walsh (h.sum_eq_zero x j)) b

def extraWkLin (g : Wk 2) : EuclideanSpace ℝ (Fin 2 × Fin e) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 2 × Fin e) where
  toFun v := WithLp.toLp 2 (fun p => wkAct g (fun i => v (i, p.2)) p.1)
  map_add' v w := by
    ext ⟨i, j⟩
    exact signFlip_add_vec _ _ _
  map_smul' c v := by
    ext ⟨i, j⟩
    exact signFlip_smul_vec _ _ _

private theorem extraWkLin_apply (g : Wk 2) (v : EuclideanSpace ℝ (Fin 2 × Fin e))
    (i : Fin 2) (j : Fin e) : extraWkLin g v (i, j) = wkAct g (fun l => v (l, j)) i := rfl

theorem extraWkLin_one (v : EuclideanSpace ℝ (Fin 2 × Fin e)) : extraWkLin 1 v = v := by
  ext ⟨i, j⟩
  exact congrFun (isGroupAct_wkAct.one (fun l : Fin 2 => v (l, j))) i

theorem extraWkLin_mul (g h : Wk 2) (v : EuclideanSpace ℝ (Fin 2 × Fin e)) :
    extraWkLin (g * h) v = extraWkLin g (extraWkLin h v) := by
  ext ⟨i, j⟩
  exact congrFun (isGroupAct_wkAct.mul g h (fun l : Fin 2 => v (l, j))) i

private theorem norm_extraWkLin (g : Wk 2) (v : EuclideanSpace ℝ (Fin 2 × Fin e)) :
    ‖extraWkLin g v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Fintype.sum_equiv (g.right.symm.prodCongr (Equiv.refl _)) _ _ fun ⟨i, j⟩ => by
    simp only [extraWkLin_apply, wkAct, norm_signFlip]
    rfl

def extraWkRep (g : Wk 2) :
    EuclideanSpace ℝ (Fin 2 × Fin e) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2 × Fin e) where
  __ := extraWkLin g
  invFun := extraWkLin g⁻¹
  left_inv v := by
    change extraWkLin g⁻¹ (extraWkLin g v) = v
    rw [← extraWkLin_mul, inv_mul_cancel, extraWkLin_one]
  right_inv v := by
    change extraWkLin g (extraWkLin g⁻¹ v) = v
    rw [← extraWkLin_mul, mul_inv_cancel, extraWkLin_one]

/-- Act on the `U₂` coordinates by permuting orthants and on the two extra blocks by
signed permutation. -/
def degreeRep (m e : ℕ) : Wk 2 →* (DegreeTarget m e ≃L[ℝ] DegreeTarget m e) where
  toFun g := (((wkTest m 2 g).toLinearEquiv.prodCongr (extraWkRep g)).withLpCongr 2)
    |>.toContinuousLinearEquiv
  map_one' := ContinuousLinearEquiv.ext (funext fun z => by
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ (extraWkLin_one z.snd)
    change wkTest m 2 1 z.fst = z.fst
    rw [map_one]
    rfl)
  map_mul' g h := ContinuousLinearEquiv.ext (funext fun z => by
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ (extraWkLin_mul g h z.snd)
    change wkTest m 2 (g * h) z.fst = wkTest m 2 g (wkTest m 2 h z.fst)
    rw [map_mul]
    rfl)

theorem degreeRep_fst (g : Wk 2) (z : DegreeTarget m e) :
    (degreeRep m e g z).fst = wkTest m 2 g z.fst := rfl

theorem degreeRep_snd (g : Wk 2) (z : DegreeTarget m e) (i : Fin 2) (j : Fin e) :
    (degreeRep m e g z).snd (i, j) = wkAct g (fun l => z.snd (l, j)) i := rfl

theorem norm_degreeRep (g : Wk 2) (z : DegreeTarget m e) : ‖degreeRep m e g z‖ = ‖z‖ := by
  have hnorm : ‖wkTest m 2 g z.fst‖ = ‖z.fst‖ := (wkSphAct m 2 0).norm_rep g z.fst
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2, degreeRep_fst, hnorm]
  simp only [show (degreeRep m e g z).snd = extraWkLin g z.snd from rfl, norm_extraWkLin]

/-- The action on the product of spheres and its target for the equivariant Hopf theorem. -/
def degreeSphAct (m e n : ℕ) : SphAct (Wk 2) 2 n (DegreeTarget m e) where
  act := (wkSphAct m 2 n).act
  norm_act := (wkSphAct m 2 n).norm_act
  act_mem_dom := (wkSphAct m 2 n).act_mem_dom
  nrm_act := (wkSphAct m 2 n).nrm_act
  rep := degreeRep m e
  norm_rep := norm_degreeRep

theorem degreeSphAct_actM (g : Wk 2) (x : Pt n) :
    (degreeSphAct m e n).actM g x = wkAct g x := actM_wkSphAct (j := m) g x

theorem finrank_degreeTarget (m e : ℕ) : Module.finrank ℝ (DegreeTarget m e) = 3 * m + 2 * e := by
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod, finrank_testSpace,
    finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rfl

theorem degreeTargetEquiv_crdNeg (i : Fin 2) (z : Crd m e) :
    degreeTargetEquiv m e (crdNeg m e i z) = degreeRep m e (Wk.flip i) (degreeTargetEquiv m e z) := by
  apply (degreeTargetEquiv m e).symm.injective
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  ext l k
  · simp only [crdNeg_apply, degreeTargetEquiv_symm_fst, degreeRep_fst, coe_wkTest_apply,
      tgtLin_apply, Wk.flip]
    change (if i ∈ walshSet k then -1 else 1) * z.1 l k =
      walsh (fun b => (degreeTargetEquiv m e z).fst.val (l, b + Pi.single i 1)) (walshSet k)
    simp only [degreeTargetEquiv_fst_apply]
    rw [walsh_translate, walsh_invW]
  · simp only [crdNeg_apply, degreeTargetEquiv_symm_snd, degreeRep_snd, degreeTargetEquiv_snd_apply]
    rw [wkAct_flip]
    by_cases h : l = i <;> simp [h]

theorem degreeTargetEquiv_crdSwap (z : Crd m e) :
    degreeTargetEquiv m e (crdSwap m e z) =
      degreeRep m e (Wk.perm (Equiv.swap 0 1)) (degreeTargetEquiv m e z) := by
  apply (degreeTargetEquiv m e).symm.injective
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  ext l k
  · simp only [crdSwap_apply, degreeTargetEquiv_symm_fst, degreeRep_fst, coe_wkTest_apply,
      tgtLin_apply, Wk.perm, degreeTargetEquiv_fst_apply, show
        Multiplicative.toAdd (1 : Multiplicative (Fin 2 → ZMod 2)) = 0 from rfl, add_zero]
    rw [walsh_comp_swap, walshSet_map_swap, walsh_invW]
  · simp only [crdSwap_apply, degreeTargetEquiv_symm_snd, degreeRep_snd, degreeTargetEquiv_snd_apply]
    rw [wkAct_perm, Equiv.symm_swap]
    rfl

/-- Equivariance for the two antipodes and the transposition implies equivariance for
the group of signed permutations of two factors. -/
theorem degreeEquivariance_of_generators (f : Pt n → DegreeTarget m e)
    (hflip : ∀ x i, f (Function.update x i (-x i)) = degreeRep m e (Wk.flip i) (f x))
    (hswap : ∀ x, f (x ∘ Equiv.swap 0 1) = degreeRep m e (Wk.perm (Equiv.swap 0 1)) (f x)) :
    ∀ g x, f (wkAct g x) = degreeRep m e g (f x) := by
  have hone (x : Pt n) : f (wkAct (1 : Wk 2) x) = degreeRep m e 1 (f x) := by
    rw [isGroupAct_wkAct.one, map_one]
    rfl
  have hmul (g h : Wk 2)
      (hg : ∀ x, f (wkAct g x) = degreeRep m e g (f x))
      (hh : ∀ x, f (wkAct h x) = degreeRep m e h (f x)) (x : Pt n) :
      f (wkAct (g * h) x) = degreeRep m e (g * h) (f x) := by
    rw [isGroupAct_wkAct.mul, hg, hh, map_mul]
    rfl
  intro g
  let a : Fin 2 → ZMod 2 := Multiplicative.toAdd g.left
  let q (i : Fin 2) : Wk 2 := if a i = 0 then 1 else Wk.flip i
  have hq (i : Fin 2) : ∀ x, f (wkAct (q i) x) = degreeRep m e (q i) (f x) := by
    dsimp [q]
    split_ifs
    · exact hone
    · intro x
      rw [wkAct_flip, hflip]
  have hright : g.right = 1 ∨ g.right = Equiv.swap 0 1 := by
    have hcases (i : Fin 2) : i = 0 ∨ i = 1 := by omega
    rcases hcases (g.right 0) with h | h
    · left
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h
      · rcases hcases (g.right 1) with h₁ | h₁
        · exact ((by decide : (0 : Fin 2) ≠ 1) (g.right.injective (h.trans h₁.symm))).elim
        · exact h₁
    · right
      apply Equiv.ext
      intro i
      fin_cases i
      · simpa using h
      · rcases hcases (g.right 1) with h₁ | h₁
        · simpa using h₁
        · exact ((by decide : (0 : Fin 2) ≠ 1) (g.right.injective (h.trans h₁.symm))).elim
  have hperm : ∀ x, f (wkAct (Wk.perm g.right) x) = degreeRep m e (Wk.perm g.right) (f x) := by
    rcases hright with h | h
    · rw [h]; exact hone
    · rw [h]; intro x; rw [wkAct_perm, Equiv.symm_swap, hswap]
  have hqright (i : Fin 2) : (q i).right = 1 := by
    dsimp [q]
    split_ifs <;> rfl
  have hqleft (i : Fin 2) : Multiplicative.toAdd (q i).left = Pi.single i (a i) := by
    dsimp [q]
    rcases zmod2_cases (a i) with h | h <;> simp [h, Wk.flip]
  have hgen : q 0 * q 1 * Wk.perm g.right = g := by
    ext i
    · simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right, hqright, Wk.perm]
      change (Multiplicative.toAdd (q 0).left + Multiplicative.toAdd (q 1).left) i = a i
      rw [hqleft, hqleft]
      fin_cases i <;> simp
    · simp [SemidirectProduct.mul_right, hqright, Wk.perm]
  rw [← hgen]
  exact hmul _ _ (hmul _ _ (hq 0) (hq 1)) hperm

/-- The orthant coordinates of a map to the product target. -/
def degreeMapF (f : Pt n → DegreeTarget m e) (x : Pt n) (l : Fin m) (b : Fin 2 → ZMod 2) : ℝ :=
  (f x).fst.val (l, b)

/-- The two extra blocks of a map to the product target. -/
def degreeMapG (f : Pt n → DegreeTarget m e) (x : Pt n) (i : Fin 2) (j : Fin e) : ℝ :=
  (f x).snd (i, j)

theorem isD4Map_degreeMaps {f : Pt n → DegreeTarget m e} (hc : Continuous f)
    (he : ∀ g x, f (wkAct g x) = degreeRep m e g (f x)) :
    IsD4Map (degreeMapF f) (degreeMapG f) := by
  have hfst : Continuous (fun x : Pt n => (f x).fst) :=
    (WithLp.continuous_fst 2 (testSpace m 2) (EuclideanSpace ℝ (Fin 2 × Fin e))).comp hc
  have hsnd : Continuous (fun x : Pt n => (f x).snd) :=
    (WithLp.continuous_snd 2 (testSpace m 2) (EuclideanSpace ℝ (Fin 2 × Fin e))).comp hc
  have hf (l : Fin m) (b : Fin 2 → ZMod 2) : Continuous (fun x => degreeMapF f x l b) :=
    (PiLp.continuous_apply 2 _ (l, b)).comp
      (continuous_subtype_val.comp hfst)
  have hg (i : Fin 2) (j : Fin e) : Continuous (fun x => degreeMapG f x i j) :=
    (PiLp.continuous_apply 2 _ (i, j)).comp hsnd
  refine ⟨continuous_pi fun l => continuous_pi (hf l), continuous_pi fun i => continuous_pi (hg i),
    fun x => mem_testSpace.mp (f x).fst.2, ?_, ?_, ?_, ?_⟩
  · intro x i l b
    simp only [← wkAct_flip, degreeMapF, he, degreeRep_fst, coe_wkTest_apply, tgtLin_apply, Wk.flip]
    rfl
  · intro x i l j
    simp only [← wkAct_flip, degreeMapG, he, degreeRep_snd]
    rw [wkAct_flip]
    by_cases h : l = i <;> simp [h]
  · intro x l b
    have h := he (Wk.perm (Equiv.swap 0 1)) x
    rw [wkAct_perm, Equiv.symm_swap] at h
    simp only [degreeMapF, h, degreeRep_fst, coe_wkTest_apply, tgtLin_apply, Wk.perm]
    change (f x).fst.val (l, (b + 0) ∘ Equiv.swap 0 1) =
      (f x).fst.val (l, b ∘ Equiv.swap 0 1)
    rw [add_zero]
  · intro x i j
    have h := he (Wk.perm (Equiv.swap 0 1)) x
    rw [wkAct_perm, Equiv.symm_swap] at h
    simp only [degreeMapG, h, degreeRep_snd, wkAct_perm, Equiv.symm_swap, Function.comp_apply]

theorem degreeTargetEquiv_coordMap_degreeMaps {f : Pt n → DegreeTarget m e} (hc : Continuous f)
    (he : ∀ g x, f (wkAct g x) = degreeRep m e g (f x)) (x : Pt n) :
    degreeTargetEquiv m e (coordMap (degreeMapF f) (degreeMapG f) x) = f x := by
  rw [degreeTargetEquiv_coordMap (isD4Map_degreeMaps hc he)]
  apply WithLp.ofLp_injective
  refine Prod.ext (Subtype.ext ?_) ?_
  · ext ⟨l, b⟩
    rfl
  · ext ⟨i, j⟩
    rfl

end TransversalEquipartitions
