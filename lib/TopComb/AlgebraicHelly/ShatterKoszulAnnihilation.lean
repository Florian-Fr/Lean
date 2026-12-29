module

public import TopComb.AlgebraicHelly.ShatterKoszulGradedAction

/-! # Nullhomotopy of the parameter forms on Koszul cohomology -/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex
open TopComb.Leray.ShatterKoszul
open Finset

universe u v w z

namespace TopComb.Leray.ShatterKoszul.RestrictionDiagram

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {F : Type v} [Field F]
    (V : RestrictionDiagram.{u,v,w} ι F) {J : Type z} [DecidableEq J] [Fintype J]

/-- Inserting an exterior slot (characteristic two, so no sign). -/
def wedgeSlot (i : J) (k : ℕ) : V.LinearKoszulArray J k →ₗ[F] V.LinearKoszulArray J k where
  toFun x I := if i ∈ I then x (I.erase i) else 0
  map_add' x y := by funext I; by_cases h : i∈I <;> simp [h]
  map_smul' a x := by funext I; by_cases h : i∈I <;> simp [h]

omit [DecidableEq ι] [Fintype ι] [Fintype J] in
@[simp] theorem wedgeSlot_apply (i : J) (k : ℕ) (x : V.LinearKoszulArray J k) (I : Finset J) :
    V.wedgeSlot i k x I = if i ∈ I then x (I.erase i) else 0 := rfl

/-- Exterior insertion increases the exterior degree by one. -/
def wedgeGroup (i : J) (e k : ℕ) : V.LinearKoszulGroup J e k →ₗ[F] V.LinearKoszulGroup J (e+1) k :=
  (V.wedgeSlot i k).restrict fun x hx I hI => by
    rw [wedgeSlot_apply]
    split_ifs with hi
    · exact hx _ (by rw [card_erase_of_mem hi]; have := card_pos.mpr ⟨i,hi⟩; omega)
    · rfl

omit [DecidableEq ι] [Fintype ι] [Fintype J] in
@[simp] theorem wedgeGroup_apply (i : J) (e k : ℕ) (x : V.LinearKoszulGroup J e k) (I : Finset J) :
    (V.wedgeGroup i e k x).1 I = V.wedgeSlot i k x.1 I := rfl

/-- The standard graded wedge-contraction identity on the slot
arrays, with two identical contributions cancelling in characteristic two. -/
theorem wedgeSlot_boundary [CharP F 2] (b : J → ι → F) (i : J) (k : ℕ)
    (x : V.LinearKoszulArray J k) (I : Finset J) :
    V.linearKoszulBoundary b k (V.wedgeSlot i k x) I +
      V.wedgeSlot i (k+1) (V.linearKoszulBoundary b k x) I = V.linearMul (b i) k (x I) := by
  classical
  rw [linearKoszulBoundary_apply,wedgeSlot_apply]
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi,linearKoszulBoundary_apply]
    have hs : (univ : Finset J) \ I.erase i = insert i (univ \ I) := by ext j; by_cases h : j=i <;> simp [h,hi]
    rw [hs,sum_insert (by simp [hi]),insert_erase hi]
    have he : (∑ j ∈ univ \ I, V.linearMul (b j) k (V.wedgeSlot i k x (insert j I))) =
        ∑ j ∈ univ \ I, V.linearMul (b j) k (x (insert j (I.erase i))) := by
      apply sum_congr rfl
      intro j hj
      have hji : j≠i := fun he => (mem_sdiff.mp hj).2 (he ▸ hi)
      rw [wedgeSlot_apply,ite_eq_left (mem_insert_of_mem hi),erase_insert_of_ne hji]
    rw [he,add_comm (V.linearMul (b i) k (x I)),← add_assoc,← two_smul F]
    rw [show (2:F) = 0 by exact CharP.cast_eq_zero F 2,zero_smul,zero_add]
  · rw [ite_eq_right hi,add_zero,sum_eq_single i]
    · rw [wedgeSlot_apply,ite_eq_left (mem_insert_self _ _),erase_insert hi]
    · intro j hj hji
      rw [wedgeSlot_apply,ite_eq_right (by simp [hji.symm,hi]),map_zero]
    · simp [hi]

omit [DecidableEq ι] [Fintype ι] [Fintype J] in
/-- Naturality of exterior insertion under coefficient diagram maps. -/
theorem Hom.mapLinearKoszulGroup_wedgeGroup {V W : RestrictionDiagram.{u,v,w} ι F}
    (f : Hom V W) (i : J) (e k : ℕ) (x : V.LinearKoszulGroup J e k) :
    f.mapLinearKoszulGroup (e+1) k (V.wedgeGroup i e k x) =
      W.wedgeGroup i e k (f.mapLinearKoszulGroup e k x) := by
  apply Subtype.ext
  funext I
  change f.mapDegree k (V.wedgeSlot i k x.1 I) = W.wedgeSlot i k (f.mapLinearKoszulArray k x.1) I
  rw [wedgeSlot_apply,wedgeSlot_apply]
  split_ifs
  · rfl
  · exact map_zero _

end TopComb.Leray.ShatterKoszul.RestrictionDiagram

namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {F : Type v} [Field F]
    (C : ShatterRestrictionCochains.{u,v,w} ι F) {J : Type z} [DecidableEq J] [Fintype J]

/-- Exterior insertion on the full bidegree arrays. -/
def arrayWedge (i : J) (q : ℤ) : C.Array (J := J) q →ₗ[F] C.Array (J := J) q where
  toFun x e k := match e with
    | 0 => 0
    | e+1 => (C.D q).wedgeGroup i e k (x e k)
  map_add' x y := by
    funext e k
    cases e with
    | zero => exact (zero_add 0).symm
    | succ e => exact map_add _ _ _
  map_smul' a x := by
    funext e k
    cases e with
    | zero => exact (smul_zero a).symm
    | succ e => exact map_smul ((C.D q).wedgeGroup i e k) a (x e k)

omit [DecidableEq ι] [Fintype ι] [Fintype J] in
@[simp] theorem arrayWedge_zero (i : J) (q : ℤ) (x : C.Array (J := J) q) (k : ℕ) :
    C.arrayWedge i q x 0 k = 0 := rfl

omit [DecidableEq ι] [Fintype ι] [Fintype J] in
@[simp] theorem arrayWedge_succ (i : J) (q : ℤ) (x : C.Array (J := J) q) (e k : ℕ) :
    C.arrayWedge i q x (e+1) k = (C.D q).wedgeGroup i e k (x e k) := rfl

omit [DecidableEq ι] [Fintype ι] [Fintype J] in
theorem arrayWedge_fixed (i : J) (N : ℕ) (p q : ℤ) {x : C.Array (J := J) q}
    (hx : x ∈ C.FixedGroup J N (p+1) q) : C.arrayWedge i q x ∈ C.FixedGroup J (N+1) p q := by
  intro e k h
  cases e with
  | zero => rfl
  | succ e =>
    rw [arrayWedge_succ,hx _ _ (by intro hh; apply h; obtain ⟨h₁,h₂⟩ := hh; constructor <;> omega),map_zero]

omit [DecidableEq ι] [Fintype ι] [Fintype J] in
theorem arrayWedge_v (i : J) (q : ℤ) (x : C.Array (J := J) (q-1)) :
    C.arrayV q (C.arrayWedge i (q-1) x) = C.arrayWedge i q (C.arrayV q x) := by
  funext e k
  cases e with
  | zero => rw [arrayV_apply,arrayWedge_zero,map_zero,arrayWedge_zero]
  | succ e =>
    rw [arrayV_apply,arrayWedge_succ,arrayWedge_succ,arrayV_apply]
    exact (C.d q).mapLinearKoszulGroup_wedgeGroup i e k (x e k)

theorem arrayWedge_h [CharP F 2] (b : J → ι → F) (i : J) (q : ℤ) (x : C.Array (J := J) q) :
    C.arrayH b q (C.arrayWedge i q x) + C.arrayWedge i q (C.arrayH b q x) = C.arrayMul (b i) q x := by
  funext e k
  cases k with
  | zero => cases e <;> simp [Pi.add_apply]
  | succ k =>
    cases e with
    | zero =>
      apply Subtype.ext
      funext I
      have h := (C.D q).wedgeSlot_boundary b i k (x 0 k).1 I
      have hb : (C.D q).linearKoszulBoundary b k (x 0 k).1 = 0 := by
        funext T
        rw [RestrictionDiagram.linearKoszulBoundary_apply]
        apply sum_eq_zero
        intro j hj
        rw [(x 0 k).2 _ (by rw [card_insert_of_notMem (mem_sdiff.mp hj).2]; omega),map_zero]
      rw [hb,map_zero,Pi.zero_apply,add_zero] at h
      simp only [Pi.add_apply,arrayH_succ,arrayWedge_succ,arrayWedge_zero,add_zero,arrayMul_succ]
      exact h
    | succ e =>
      apply Subtype.ext
      funext I
      exact (C.D q).wedgeSlot_boundary b i k (x (e+1) k).1 I

variable [CharP F 2]

/-- Exterior insertion shifts the internal degree by one and the total
cochain degree by minus one. -/
def bicomplexWedge (b : J → ι → F) (i : J) (N : ℕ) :
    (C.linearKoszulBicomplex b N).Array →ₗ[F] (C.linearKoszulBicomplex b (N+1)).Array where
  toFun x p q := ⟨C.arrayWedge i q (x (p+1) q).1,C.arrayWedge_fixed i N p q (x (p+1) q).2⟩
  map_add' x y := by
    funext p q
    apply Subtype.ext
    exact map_add (C.arrayWedge i q) _ _
  map_smul' a x := by
    funext p q
    apply Subtype.ext
    exact map_smul (C.arrayWedge i q) a _

theorem bicomplexWedge_diag (b : J → ι → F) (i : J) (N : ℕ) (n : ℤ)
    {x : (C.linearKoszulBicomplex b N).Array} (hx : x ∈ (C.linearKoszulBicomplex b N).Diag n) :
    C.bicomplexWedge b i N x ∈ (C.linearKoszulBicomplex b (N+1)).Diag (n-1) := by
  intro p q hp
  apply Subtype.ext
  change C.arrayWedge i q (x (p+1) q).1 = 0
  rw [hx (p+1) q (by omega)]
  exact map_zero _

/-- The total differential identity D H + H D = multiplication by the
parameter. The vertical terms commute and cancel in characteristic two. -/
theorem bicomplexWedge_D (b : J → ι → F) (i : J) (N : ℕ)
    (x : (C.linearKoszulBicomplex b N).Array) :
    (C.linearKoszulBicomplex b (N+1)).D (C.bicomplexWedge b i N x) +
      C.bicomplexWedge b i N ((C.linearKoszulBicomplex b N).D x) =
      (C.linearKoszulMul b (b i) N).arrayMap x := by
  change (∀ p q, C.FixedGroup J N p q) at x
  funext p q
  apply Subtype.ext
  change (C.arrayV q (C.arrayWedge i (q-1) (x (p+1) (q-1)).1) +
      C.arrayH b q (C.arrayWedge i q (x (p-1+1) q).1)) +
      C.arrayWedge i q (C.arrayV q (x (p+1) (q-1)).1 + C.arrayH b q (x (p+1-1) q).1) =
      C.arrayMul (b i) q (x p q).1
  rw [map_add,C.arrayWedge_v]
  rw [show p-1+1=p by omega,show p+1-1=p by omega]
  rw [add_add_add_comm,← two_smul F,show (2:F)=0 by exact CharP.cast_eq_zero F 2,zero_smul,zero_add]
  exact C.arrayWedge_h b i q (x p q).1

/-- Parameter annihilation on every homogeneous total cohomology
group, proved by the explicit exterior-insertion nullhomotopy. -/
theorem linearKoszulMul_parameter_homology_zero (b : J → ι → F) (i : J) (N : ℕ) (n : ℤ) :
    homologyMap (C.linearKoszulMul b (b i) N).totalMap n = 0 := by
  let K := (C.linearKoszulBicomplex b N).total
  let K' := (C.linearKoszulBicomplex b (N+1)).total
  let f := (C.linearKoszulMul b (b i) N).totalMap
  change homologyMap f n = 0
  apply ModuleCat.hom_ext
  ext x : 1
  obtain ⟨z,rfl⟩ := K.moduleCat_homologyπ_surjective n x
  rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply]
  change K'.homologyπ n (cyclesMap f n z) = 0
  apply (K'.moduleCat_homologyπ_eq_zero_iff (show (ComplexShape.up ℤ).prev n=n-1 by simp) _).mpr
  let x₀ : K.X n := K.iCycles n z
  let y : K'.X (n-1) := ⟨C.bicomplexWedge b i N x₀.1,C.bicomplexWedge_diag b i N n x₀.2⟩
  refine ⟨y,?_⟩
  apply K'.moduleCat_iCycles_injective n
  rw [moduleCat_iCycles_toCycles_apply,moduleCat_iCycles_cyclesMap_apply]
  apply Subtype.ext
  have hx := K.moduleCat_d_iCycles_apply n (n+1) z
  have hx' : (C.linearKoszulBicomplex b N).D x₀.1 = 0 := by
    have h := (C.linearKoszulBicomplex b N).total_d_apply (n:=n) (m:=n+1) rfl x₀
    exact h.symm.trans (congrArg (fun x : K.X (n+1) => x.1) hx)
  have he := C.bicomplexWedge_D b i N x₀.1
  rw [hx',map_zero,add_zero] at he
  change ((C.linearKoszulBicomplex b (N+1)).total.d (n-1) n y).1 =
    (C.linearKoszulMul b (b i) N).arrayMap x₀.1
  rw [(C.linearKoszulBicomplex b (N+1)).total_d_apply (by omega)]
  exact he

end TopComb.AlgebraicHelly.ShatterRestrictionCochains
