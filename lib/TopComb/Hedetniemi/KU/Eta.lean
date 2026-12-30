module

public import TopComb.Hedetniemi.KU.CPProduct

/-!
# Products of scaled pairs and the order of the Hopf class on real projective space

Products of finitely many scaled pairs descend to the cylinder quotient (`descends`). On real
projective space the reduced class `eta h` of the complexified tautological line has additive
order `2^h` (`eta_order`), and the Euler class power that controls the obstruction does not
vanish (`required_euler_nonzero`).
-/

@[expose] public section

noncomputable section
open scoped unitInterval

noncomputable section
namespace TopComb.Hedetniemi.KU
open KTheory Matrix
open scoped Kronecker

namespace ScaledPair
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The pullback of a scaled pair along a continuous map. -/
def comp (A : ScaledPair X ι) (f : C(Y,X)) : ScaledPair Y ι where
  p := A.p ∘ f
  q := A.q ∘ f
  w := A.w ∘ f
  scale := A.scale ∘ f
  cp := A.cp.comp f.continuous
  cq := A.cq.comp f.continuous
  cw := A.cw.comp f.continuous
  cs := A.cs.comp f.continuous
  hp x := A.hp (f x)
  hq x := A.hq (f x)
  psa x := A.psa (f x)
  qsa x := A.qsa (f x)
  hs x := A.hs (f x)
  wsp x := A.wsp (f x)
  qsw x := A.qsw (f x)
  hleft x := A.hleft (f x)
  hright x := A.hright (f x)

theorem comp_value (A : ScaledPair X ι) (f : C(Y,X)) :
    (A.comp f).value = pull f A.value := by
  unfold value
  rw [map_sub,pull_toK,pull_toK]
  rfl

/-- The scaled pair obtained by reindexing the matrices along an equivalence. -/
def reindexPair (A : ScaledPair X ι) (e : ι≃κ) : ScaledPair X κ where
  p := fun x => reindex e e (A.p x)
  q := fun x => reindex e e (A.q x)
  w := fun x => reindex e e (A.w x)
  scale := A.scale
  cp := A.cp.matrix_reindex e e
  cq := A.cq.matrix_reindex e e
  cw := A.cw.matrix_reindex e e
  cs := A.cs
  hp x := by simp [reindex_apply,submatrix_mul_equiv,A.hp]
  hq x := by simp [reindex_apply,submatrix_mul_equiv,A.hq]
  psa x := by simp [A.psa]
  qsa x := by simp [A.qsa]
  hs := A.hs
  wsp x := by simp [reindex_apply,submatrix_mul_equiv,A.wsp]
  qsw x := by simp [reindex_apply,submatrix_mul_equiv,A.qsw]
  hleft x := by simp [reindex_apply,submatrix_mul_equiv,conjTranspose_submatrix,A.hleft]; rfl
  hright x := by simp [reindex_apply,submatrix_mul_equiv,conjTranspose_submatrix,A.hright]; rfl

theorem reindexPair_value (A : ScaledPair X ι) (e : ι≃κ) :
    (A.reindexPair e).value = A.value := by
  unfold value
  congr 1
  · apply Proj.toK_eq_of_mvnEquiv
    let B := A.reindexPair e
    have hA : MvNEquiv A.p A.pProj := Proj.mvnEquiv_ofReindex _ _ _ _ _
    have hB : MvNEquiv B.p B.pProj := Proj.mvnEquiv_ofReindex _ _ _ _ _
    have hAB : MvNEquiv A.p B.p := mvnEquiv_reindex A.cp A.hp A.psa e
    exact (hB.symm.trans hAB.symm).trans hA
  · apply Proj.toK_eq_of_mvnEquiv
    let B := A.reindexPair e
    have hA : MvNEquiv A.q A.qProj := Proj.mvnEquiv_ofReindex _ _ _ _ _
    have hB : MvNEquiv B.q B.qProj := Proj.mvnEquiv_ofReindex _ _ _ _ _
    have hAB : MvNEquiv A.q B.q := mvnEquiv_reindex A.cq A.hq A.qsa e
    exact (hB.symm.trans hAB.symm).trans hA

/-- The neutral difference class, with zero scale. -/
def unit (X : Type) [TopologicalSpace X] : ScaledPair X (Fin 1) where
  p := fun _ => 1
  q := fun _ => 0
  w := fun _ => 0
  scale := fun _ => 0
  cp := continuous_const
  cq := continuous_const
  cw := continuous_const
  cs := continuous_const
  hp x := by simp
  hq x := by simp
  psa x := by simp
  qsa x := by simp
  hs x := le_rfl
  wsp x := by simp
  qsw x := by simp
  hleft x := by simp
  hright x := by simp

theorem unit_value (X : Type) [TopologicalSpace X] : (unit X).value = 1 := by
  unfold value
  have hp : MvNEquiv (unit X).p (Proj.one X 1) := by
    exact MvNEquiv.refl_of continuous_const (fun _ => one_mul 1) (fun _ => conjTranspose_one)
  have hq : MvNEquiv (unit X).q (Proj.zero X 1) := by
    exact MvNEquiv.refl_of continuous_const (fun _ => zero_mul 0) (fun _ => conjTranspose_zero)
  have hp' : MvNEquiv (unit X).p (unit X).pProj := Proj.mvnEquiv_ofReindex _ _ _ _ _
  have hq' : MvNEquiv (unit X).q (unit X).qProj := Proj.mvnEquiv_ofReindex _ _ _ _ _
  rw [Proj.toK_eq_of_mvnEquiv (hp'.symm.trans hp),Proj.toK_eq_of_mvnEquiv (hq'.symm.trans hq),
    Proj.toK_one,Proj.toK_zero,Nat.cast_one,sub_zero]

end ScaledPair

/-- A scaled pair together with the size of its matrices. -/
structure PackedPair (X : Type) [TopologicalSpace X] where
  /-- The size of the matrices. -/
  n : ℕ
  /-- The scaled pair. -/
  data : ScaledPair X (Fin n)

namespace PackedPair
variable {X : Type} [TopologicalSpace X]
/-- The unit scaled pair, packed. -/
def unit : PackedPair X := ⟨1,ScaledPair.unit X⟩
/-- The product of two packed scaled pairs. -/
def mul (A B : PackedPair X) : PackedPair X :=
  ⟨_,(A.data.prod B.data).reindexPair (Fintype.equivFin _)⟩
/-- The product of a list of packed scaled pairs. -/
def prodList : List (PackedPair X) → PackedPair X
  | [] => unit
  | A :: L => mul A (prodList L)

theorem mul_value (A B : PackedPair X) :
    (mul A B).data.value = A.data.value * B.data.value := by
  rw [mul,ScaledPair.reindexPair_value,ScaledPair.prod_value]

theorem prodList_value (L : List (PackedPair X)) :
    (prodList L).data.value = (L.map (fun A => A.data.value)).prod := by
  induction L with
  | nil => exact ScaledPair.unit_value X
  | cons A L ih => rw [prodList,mul_value,ih,List.map_cons,List.prod_cons]

theorem prodList_scale (L : List (PackedPair X)) (x : X) :
    (prodList L).data.scale x = (L.map (fun A => A.data.scale x)).sum := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    change A.data.scale x + (prodList L).data.scale x = _
    rw [ih,List.map_cons,List.sum_cons]

theorem prodList_positive (L : List (PackedPair X)) (x : X)
    (h : ∃ A ∈ L, 0 < A.data.scale x) :
    0 < (prodList L).data.scale x := by
  induction L with
  | nil => simp at h
  | cons A L ih =>
    obtain ⟨B,hB,hp⟩ := h
    rw [List.mem_cons] at hB
    change 0 < A.data.scale x + (prodList L).data.scale x
    rcases hB with rfl | hB
    · exact add_pos_of_pos_of_nonneg hp ((prodList L).data.hs x)
    · exact add_pos_of_nonneg_of_pos (A.data.hs x) (ih ⟨B,hB,hp⟩)

end PackedPair
end TopComb.Hedetniemi.KU

noncomputable section
namespace TopComb.Hedetniemi.KU
open KTheory Matrix Topology
open scoped Matrix
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [NormalSpace X]
variable {A : Set X} (hA : IsClosed A)
variable (q : C(X,Y)) (hq : IsQuotientMap q)
variable (hfiber : ∀ x y, q x = q y → x=y ∨ x∈A ∧ y∈A)

include hA hq hfiber in
/-- A relative class descends to the quotient collapsing a closed subset, insofar as
its absolute image is concerned. The proof uses actual partial-isometry extension. -/
theorem triple_descends {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (L : Triple X A ι κ) :
    ∃ u : K Y, pull q u = L.toK := by
  obtain ⟨N, hN, hIso⟩ := L.exists_iso_q_eq_one
  have hL : L.toK = N.toK := by
    have h := hIso.toK_eq
    rw [Triple.toK_sum, Triple.IsTrivial.toK_eq_zero L.isTrivial_complQ, add_zero] at h
    exact h
  obtain ⟨S, hcS, hS, hSA⟩ := exists_partialIsometry_extension hA N.continuous_p
    N.p_mul_self N.p_conjTranspose N.v N.continuous_v N.v_left
  let R : X → Matrix (κ ⊕ (ι ⊕ κ)) (κ ⊕ (ι ⊕ κ)) ℂ := fun x => S x * (S x)ᴴ
  have hR : Continuous R := hcS.matrix_mul hcS.matrix_conjTranspose
  have hRsa (x : X) : (R x)ᴴ = R x := by simp [R, conjTranspose_mul]
  have hRidem (x : X) : R x * R x = R x := by
    simp only [R, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((S x)ᴴ), hS x]
    have h := mul_eq_of_conjTranspose_mul_self (hS x) (N.p_mul_self x)
    rw [← Matrix.mul_assoc, h]
  have hconst (x : A) : R x = fromBlocks (1 : Matrix κ κ ℂ) 0 0 0 := by
    change S x * (S x)ᴴ = _
    rw [hSA, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols]
    simp [N.v_right x, hN x]
  have hRfib (x y : X) (h : q x = q y) : R x = R y := by
    rcases hfiber x y h with rfl | ⟨hx,hy⟩
    · rfl
    · exact (hconst ⟨x,hx⟩).trans (hconst ⟨y,hy⟩).symm
  let RY : Y → Matrix (κ ⊕ (ι ⊕ κ)) (κ ⊕ (ι ⊕ κ)) ℂ :=
    fun y => R ((hq.surjective y).choose)
  have hRY (x : X) : RY (q x) = R x := hRfib _ _ ((hq.surjective (q x)).choose_spec)
  have hcRY : Continuous RY := hq.continuous_iff.mpr (by
    have h : RY ∘ q = R := funext hRY
    rwa [h])
  have hpRY (y : Y) : RY y * RY y = RY y := hRidem _
  have hsRY (y : Y) : (RY y)ᴴ = RY y := hRsa _
  let E := Proj.ofReindex (Fintype.equivFin _) RY hcRY hpRY hsRY
  let Z := Proj.one Y (Fintype.card κ)
  have hM : MvNEquiv N.p R := ⟨N.p_mul_self,hRidem,S,hcS,hS,fun _ => rfl⟩
  have hMR : MvNEquiv R (E.comp q) := by
    apply (Proj.mvnEquiv_ofReindex (Fintype.equivFin _) R hR hRidem hRsa).congr_right
    intro x
    change reindex _ _ (R x) = reindex _ _ (RY (q x))
    rw [hRY]
  have hMQ : MvNEquiv N.q (Z.comp q) := by
    apply (Proj.mvnEquiv_ofReindex (Fintype.equivFin κ) N.q N.continuous_q N.q_mul_self
        N.q_conjTranspose).congr_right
    intro x
    rw [Proj.ofReindex_apply, hN]
    simp [Z]
  refine ⟨E.toK - Z.toK, ?_⟩
  rw [map_sub, pull_toK, pull_toK, hL, N.toK_eq _ _ (hM.trans hMR) hMQ]

include hA hq hfiber in
theorem descends (u : K X) (hu : pull (KRel.incl A) u = 0) :
    ∃ v : K Y, pull q v = u := by
  obtain ⟨ξ,hξ⟩ := KRel.exists_toK_eq hu
  obtain ⟨n,m,L,rfl⟩ := KRel.exists_eq_cls hA ξ
  rw [KRel.toK_cls] at hξ
  obtain ⟨v,hv⟩ := triple_descends hA q hq hfiber L
  exact ⟨v,hv.trans hξ⟩
end TopComb.Hedetniemi.KU

noncomputable section
namespace TopComb.Hedetniemi.KU
open KTheory

/-- The real projective space `ℝP^{2h+1}`. -/
abbrev RP (h : ℕ) := TauCeti.RealProjectiveSpace (2*h+1)
/-- The reduced K-theory class of the complexified tautological line on `ℝP^{2h+1}`. -/
def eta (h : ℕ) : K (RP h) := (rpLineC (2*h+1)).toK - 1
/-- The class `-eta h`. -/
def euler (h : ℕ) : K (RP h) := -(eta h)

theorem eta_order (h : ℕ) : addOrderOf (eta h) = 2^h :=
  addOrderOf_rpLineC_sub_one h

theorem euler_eq_one_sub (h : ℕ) :
    euler h = 1 - (rpLineC (2*h+1)).toK := by
  unfold euler eta
  ring

theorem euler_sq (h : ℕ) : euler h ^ 2 = 2 * euler h := by
  have H := two_mul_rpLineC_sub_one_add_sq h
  change 2 * eta h + (eta h)^2 = 0 at H
  unfold euler
  linear_combination H

theorem euler_pow_succ (h i : ℕ) :
    euler h ^ (i+1) = (2 : K (RP h))^i * euler h := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i+1+1=(i+1)+1 by omega, pow_succ (euler h) (i+1), ih, pow_succ (2 : K (RP h)) i]
    calc
      2 ^ i * euler h * euler h = 2^i * (euler h)^2 := by ring
      _ = _ := by rw [euler_sq]; ring

theorem euler_power_nonzero (h r i : ℕ) (hh : r+i < h) :
    (2 : K (RP h))^r * euler h ^ (i+1) ≠ 0 := by
  rw [euler_pow_succ, ← mul_assoc, ← pow_add]
  intro he
  rw [euler, mul_neg, neg_eq_zero] at he
  have he' : (2^(r+i):ℕ) • eta h = 0 := by
    simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using he
  have hd := (addOrderOf_dvd_iff_nsmul_eq_zero).2 he'
  rw [eta_order] at hd
  have hp : 0 < (2:ℕ)^(r+i) := pow_pos (by decide) _
  have hl := Nat.le_of_dvd hp hd
  have hlt : (2:ℕ)^(r+i) < 2^h := Nat.pow_lt_pow_right (by decide) hh
  omega

theorem required_euler_nonzero (k r : ℕ) (hk : 0 < k) :
    (2 : K (RP (k+r)))^r *
      (1 - (rpLineC (2*(k+r)+1)).toK)^k ≠ 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [← euler_eq_one_sub]
  apply euler_power_nonzero
  omega

end TopComb.Hedetniemi.KU
