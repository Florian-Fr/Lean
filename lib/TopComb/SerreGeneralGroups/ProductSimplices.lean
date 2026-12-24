module

public import TopComb.SerreGeneralGroups.SimplexCochains
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import all TauCeti.AlgebraicTopology.SimplicialSet.Shuffle

/-!
# Cochains of the product of a simplex and a simplicial set

Let `Y` be a simplicial set with a subcomplex `D`. A function `x` on the simplices of degree `p + q`
of `Δ[p] × Y` has the value `TopComb.shuffleValue x`, a function on the `q`-simplices of `Y`: the
value on `f` is the value of `x` on the shuffle product of the simplex of `Δ[p]` and `f`. This is
the slant product with the fundamental chain of `Δ[p]`.

* `TopComb.shuffleValue_cobd`: the value of a coboundary;
* `TopComb.isRelCobd_of_shuffleValue`: a cocycle that vanishes on `∂Δ[p] × Y ∪ Δ[p] × D` is the
  coboundary of a cochain that vanishes there, if its value is the coboundary of a cochain that
  vanishes on `D`;
* `TopComb.exists_shuffleValue`: every cocycle of `(Y, D)` is, up to a coboundary, the value of a
  cocycle that vanishes on `∂Δ[p] × Y ∪ Δ[p] × D`;
* `TopComb.shuffleValue_backCochain`: for the cochain `(α, f) ↦ z (f_q)`, if the front `p`-face of
  `α` is the simplex of `Δ[p]`, and `0` otherwise, where `f_q` is the back `q`-face of `f`, the
  value is `z`.

So the relative cohomology of `(Δ[p], ∂Δ[p]) × (Y, D)` in degree `p + q` is the relative cohomology
of `(Y, D)` in degree `q`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k] {Y Y' : SSet.{0}} (D : Y.Subcomplex)

local notation "kk" => ModuleCat.of k k

/-! ### The value on a shuffle product -/

/-- The value of a function on the simplices of `Δ[p] × Y` on the shuffle product of the simplex of
`Δ[p]` with a simplex of `Y`. -/
def shuffleValue (p q n : ℕ) (h : p + q = n) :
    ((Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌ → k) →ₗ[k] (Y _⦋q⦌ → k) where
  toFun φ f := chainEval (φ ∘ (Δ[p] ◁ SSet.yonedaEquiv.symm f).app (op ⦋n⦌))
    (shuffleChain kk p q n h)
  map_add' _ _ := funext fun _ ↦ chainEval_fun_add _ _ _
  map_smul' a _ := funext fun _ ↦ chainEval_fun_smul a _ _

theorem shuffleValue_apply {p q n : ℕ} (h : p + q = n) (φ : (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌ → k)
    (f : Y _⦋q⦌) : shuffleValue p q n h φ f =
      chainEval (φ ∘ (Δ[p] ◁ SSet.yonedaEquiv.symm f).app (op ⦋n⦌)) (shuffleChain kk p q n h) := rfl

theorem shuffleValue_comp {p q n : ℕ} (h : p + q = n) (g : Y ⟶ Y')
    (φ : (Δ[p] ⊗ Y' : SSet.{0}) _⦋n⦌ → k) :
    shuffleValue p q n h (φ ∘ (Δ[p] ◁ g).app (op ⦋n⦌)) =
      shuffleValue p q n h φ ∘ g.app (op ⦋q⦌) := by
  funext f
  rw [Function.comp_apply, shuffleValue_apply, shuffleValue_apply, ← yonedaEquiv_symm_comp]
  rfl

/-- The function `x` restricted to the face `δ^j × Y` of `Δ[p + 1] × Y`. -/
def faceRestrict {p n : ℕ} (j : Fin (p + 2)) (φ : (Δ[p + 1] ⊗ Y : SSet.{0}) _⦋n⦌ → k) :
    (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌ → k :=
  φ ∘ (stdSimplex.δ j ▷ Y).app (op ⦋n⦌)

theorem shuffleValue_zero_left (q : ℕ) (h : 0 + q = q) (φ : (Δ[0] ⊗ Y : SSet.{0}) _⦋q⦌ → k)
    (f : Y _⦋q⦌) : shuffleValue 0 q q h φ f = φ (stdSimplex.const 0 0 _, f) := by
  rw [shuffleValue_apply,
    shuffleChain_zero_left kk q h (SSet.yonedaEquiv.symm (stdSimplex.const 0 0 _)),
    chainEval_ι]
  refine congrArg φ (Prod.ext (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _) ?_)
  exact yonedaEquiv_symm_app_id f

theorem chainEval_sum_faces {K L : SSet.{0}} {n : ℕ} {ι : Type*} [Fintype ι] (g : ι → (L ⟶ K))
    (a : ι → ℤ) (φ : K _⦋n⦌ → k) (c : kk ⟶ (L.chainComplex kk).X n) :
    chainEval φ (c ≫ ∑ j, a j • (chainComplexMap (g j) kk).f n) =
      ∑ j, a j • chainEval (φ ∘ (g j).app (op ⦋n⦌)) c := by
  rw [Preadditive.comp_sum, chainEval_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Preadditive.comp_zsmul, chainEval_zsmul, chainEval_map]

/-- **The value of a coboundary**: the alternating sum of the values on the faces of the simplex and
the coboundary of the value. -/
theorem shuffleValue_cobd {p q n : ℕ} (h : p + 1 + (q + 1) = n + 1)
    (φ : (Δ[p + 1] ⊗ Y : SSet.{0}) _⦋n⦌ → k) :
    shuffleValue (p + 1) (q + 1) (n + 1) h (simplexCobd _ n φ) =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
          shuffleValue p (q + 1) n (by omega) (faceRestrict j φ) +
        (-1 : ℤ) ^ (p + 1) • simplexCobd Y q (shuffleValue (p + 1) q n (by omega) φ) := by
  funext f
  rw [shuffleValue_apply, ← simplexCobd_comp, ← chainEval_d, shuffleChain_d_succ_succ,
    chainEval_add, chainEval_zsmul, chainEval_sum_faces, chainEval_sum_faces, Pi.add_apply,
    Finset.sum_apply]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ rfl) (congrArg _ ?_)
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
  rw [shuffleValue_apply, ← stdSimplex.δ_comp_yonedaEquiv_symm]
  rfl

theorem shuffleValue_cobd_zero {p n : ℕ} (h : p + 1 + 0 = n + 1)
    (φ : (Δ[p + 1] ⊗ Y : SSet.{0}) _⦋n⦌ → k) :
    shuffleValue (p + 1) 0 (n + 1) h (simplexCobd _ n φ) =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
          shuffleValue p 0 n (by omega) (faceRestrict j φ) := by
  funext f
  rw [shuffleValue_apply, ← simplexCobd_comp, ← chainEval_d, shuffleChain_d_succ_zero,
    chainEval_sum_faces, Finset.sum_apply]
  rfl

theorem shuffleValue_cobd_left {q : ℕ} (h : 0 + (q + 1) = q + 1)
    (φ : (Δ[0] ⊗ Y : SSet.{0}) _⦋q⦌ → k) :
    shuffleValue 0 (q + 1) (q + 1) h (simplexCobd _ q φ) =
      simplexCobd Y q (shuffleValue 0 q q (zero_add q) φ) := by
  funext f
  rw [shuffleValue_zero_left]
  refine (simplexCobd_apply (K := (Δ[0] ⊗ Y : SSet.{0})) φ _).trans
    (Eq.trans ?_ (simplexCobd_apply _ f).symm)
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun a : k ↦ (-1 : ℤ) ^ (j : ℕ) • a) ?_
  exact (shuffleValue_zero_left q _ φ _).symm

/-! ### The boundary and the horn -/

/-- The subcomplex `∂Δ[p] × Y ∪ Δ[p] × D`. -/
def boxSub (p : ℕ) : (Δ[p] ⊗ Y : SSet.{0}).Subcomplex :=
  (boundary p).preimage (CartesianMonoidalCategory.fst _ _) ⊔
    D.preimage (CartesianMonoidalCategory.snd _ _)

/-- The subcomplex `Λ × Y ∪ Δ[p] × D`, where `Λ` is the union of the faces that contain the vertex
`0`. -/
def hornSub (p : ℕ) : (Δ[p] ⊗ Y : SSet.{0}).Subcomplex :=
  (horn p 0).preimage (CartesianMonoidalCategory.fst _ _) ⊔
    D.preimage (CartesianMonoidalCategory.snd _ _)

variable {D}

theorem mem_boxSub {p n : ℕ} {z : (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌} : z ∈ (boxSub D p).obj (op ⦋n⦌) ↔
    z.1 ∈ (boundary p).obj (op ⦋n⦌) ∨ z.2 ∈ D.obj (op ⦋n⦌) := Iff.rfl

theorem mem_hornSub {p n : ℕ} {z : (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌} : z ∈ (hornSub D p).obj (op ⦋n⦌) ↔
    z.1 ∈ (horn p 0).obj (op ⦋n⦌) ∨ z.2 ∈ D.obj (op ⦋n⦌) := Iff.rfl

theorem face_mem_boundary {p n : ℕ} (j : Fin (p + 2)) (α : (Δ[p] : SSet.{0}) _⦋n⦌) :
    (stdSimplex.δ j).app _ α ∈ (boundary (p + 1)).obj (op ⦋n⦌) := by
  rw [mem_boundary_iff_notMem_range]
  refine ⟨j, ?_⟩
  rintro ⟨i, hi⟩
  exact Fin.succAbove_ne j (α i) hi

theorem face_mem_horn {p n : ℕ} {j : Fin (p + 2)} (hj : j ≠ 0) (α : (Δ[p] : SSet.{0}) _⦋n⦌) :
    (stdSimplex.δ j).app _ α ∈ (horn (p + 1) 0).obj (op ⦋n⦌) := by
  rw [mem_horn_iff_notMem_range]
  refine ⟨j, hj, ?_⟩
  rintro ⟨i, hi⟩
  exact Fin.succAbove_ne j (α i) hi

theorem face_zero_mem_horn_iff {p n : ℕ} (α : (Δ[p] : SSet.{0}) _⦋n⦌) :
    (stdSimplex.δ 0).app _ α ∈ (horn (p + 1) 0).obj (op ⦋n⦌) ↔
      α ∈ (boundary p).obj (op ⦋n⦌) := by
  rw [mem_horn_iff_notMem_range, mem_boundary_iff_notMem_range]
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
    exact ⟨j, fun ⟨i, hi⟩ ↦ h ⟨i, congrArg Fin.succ hi⟩⟩
  · rintro ⟨j, h⟩
    exact ⟨j.succ, Fin.succ_ne_zero j, fun ⟨i, hi⟩ ↦ h ⟨i, Fin.succ_injective _ hi⟩⟩

theorem face_zero_injective {p n : ℕ} :
    Function.Injective ((stdSimplex.δ (0 : Fin (p + 2)) : (Δ[p] : SSet.{0}) ⟶ Δ[p + 1]).app
      (op ⦋n⦌)) := fun _ _ h ↦
  stdSimplex.ext _ _ fun i ↦ Fin.succ_injective _
    (congrArg (fun γ : (Δ[p + 1] : SSet.{0}) _⦋n⦌ ↦ γ i) h)

theorem mem_horn_or_exists_face {p n : ℕ} {α : (Δ[p + 1] : SSet.{0}) _⦋n⦌}
    (h : α ∈ (boundary (p + 1)).obj (op ⦋n⦌)) : α ∈ (horn (p + 1) 0).obj (op ⦋n⦌) ∨
      ∃ β : (Δ[p] : SSet.{0}) _⦋n⦌, (stdSimplex.δ 0).app _ β = α := by
  rw [mem_boundary_iff_notMem_range] at h
  obtain ⟨j, hj⟩ := h
  by_cases h₀ : j = 0
  · subst h₀
    refine Or.inr ⟨stdSimplex.objMk ⟨fun i ↦ (α i).pred fun h ↦ hj ⟨i, h⟩, fun i i' h ↦ ?_⟩, ?_⟩
    · exact Fin.pred_le_pred_iff.2 (stdSimplex.monotone_apply α h)
    · exact stdSimplex.ext _ _ fun i ↦ Fin.succ_pred (α i) fun h ↦ hj ⟨i, h⟩
  · rw [mem_horn_iff_notMem_range]
    exact Or.inl ⟨j, h₀, hj⟩

theorem VanishesOn.faceRestrict_box {p n : ℕ} {φ : (Δ[p + 1] ⊗ Y : SSet.{0}) _⦋n⦌ → k}
    (h : VanishesOn (boxSub D (p + 1)) φ) (j : Fin (p + 2)) : faceRestrict j φ = 0 :=
  funext fun z ↦ h _ (mem_boxSub.2 (Or.inl (face_mem_boundary j z.1)))

theorem VanishesOn.faceRestrict_horn {p n : ℕ} {φ : (Δ[p + 1] ⊗ Y : SSet.{0}) _⦋n⦌ → k}
    (h : VanishesOn (hornSub D (p + 1)) φ) {j : Fin (p + 2)} (hj : j ≠ 0) :
    faceRestrict j φ = 0 :=
  funext fun z ↦ h _ (mem_hornSub.2 (Or.inl (face_mem_horn hj z.1)))

theorem VanishesOn.faceRestrict_zero {p n : ℕ} {φ : (Δ[p + 1] ⊗ Y : SSet.{0}) _⦋n⦌ → k}
    (h : VanishesOn (hornSub D (p + 1)) φ) : VanishesOn (boxSub D p) (faceRestrict 0 φ) := by
  rintro z hz
  refine h _ (mem_hornSub.2 ?_)
  exact (mem_boxSub.1 hz).imp (face_zero_mem_horn_iff z.1).2 id

theorem simplexCobd_faceRestrict {p n : ℕ} (j : Fin (p + 2))
    (φ : (Δ[p + 1] ⊗ Y : SSet.{0}) _⦋n⦌ → k) :
    simplexCobd _ n (faceRestrict j φ) = faceRestrict j (simplexCobd _ n φ) :=
  simplexCobd_comp _ _

/-- A function on the simplices of `Δ[p] × Y`, extended by zero to `Δ[p + 1] × Y` from the face
without the vertex `0`. -/
def faceExtend {p n : ℕ} (w : (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌ → k) :
    (Δ[p + 1] ⊗ Y : SSet.{0}) _⦋n⦌ → k := by
  classical
  exact fun z ↦ if h : ∃ β : (Δ[p] : SSet.{0}) _⦋n⦌, (stdSimplex.δ 0).app _ β = z.1 then
    w (h.choose, z.2) else 0

theorem faceRestrict_faceExtend {p n : ℕ} (w : (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌ → k) :
    faceRestrict 0 (faceExtend w) = w := by
  funext z
  have h : ∃ β : (Δ[p] : SSet.{0}) _⦋n⦌,
      (stdSimplex.δ 0).app _ β = ((stdSimplex.δ 0 ▷ Y).app (op ⦋n⦌) z).1 := ⟨z.1, rfl⟩
  refine (dite_eq_left h).trans (congrArg w (Prod.ext ?_ rfl))
  exact face_zero_injective h.choose_spec

theorem vanishesOn_faceExtend {p n : ℕ} {w : (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌ → k}
    (hw : VanishesOn (boxSub D p) w) : VanishesOn (hornSub D (p + 1)) (faceExtend w) := by
  intro z hz
  by_cases h : ∃ β : (Δ[p] : SSet.{0}) _⦋n⦌, (stdSimplex.δ 0).app _ β = z.1
  · refine (dite_eq_left h).trans (hw _ (mem_boxSub.2 ?_))
    refine (mem_hornSub.1 hz).imp (fun h' ↦ (face_zero_mem_horn_iff _).1 ?_) id
    rw [h.choose_spec]
    exact h'
  · exact dite_eq_right h

theorem vanishesOn_box_of_horn {p n : ℕ} {φ : (Δ[p + 1] ⊗ Y : SSet.{0}) _⦋n⦌ → k}
    (h : VanishesOn (hornSub D (p + 1)) φ) (h₀ : faceRestrict 0 φ = 0) :
    VanishesOn (boxSub D (p + 1)) φ := by
  rintro ⟨α, f⟩ hz
  rcases mem_boxSub.1 hz with hα | hf
  · rcases mem_horn_or_exists_face hα with hα | ⟨β, rfl⟩
    · exact h _ (mem_hornSub.2 (Or.inl hα))
    · exact congrFun h₀ (β, f)
  · exact h _ (mem_hornSub.2 (Or.inr hf))

/-! ### The horn is a deformation retract up to the vertex -/

/-- The contraction of `Δ[p]` onto the vertex `0`. -/
def vertexContraction (p : ℕ) : (Δ[p] ⊗ Δ[1] : SSet.{0}) ⟶ Δ[p] where
  app m := ↾fun z ↦ stdSimplex.objMk
    ⟨fun i ↦ if stdSimplex.asOrderHom z.2 i = 0 then 0 else stdSimplex.asOrderHom z.1 i,
      fun i i' h ↦ by
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact le_rfl
        · exact Fin.zero_le _
        · refine absurd (le_antisymm ?_ (Fin.zero_le _)) h₁
          rw [← h₂]
          exact (stdSimplex.asOrderHom z.2).monotone h
        · exact (stdSimplex.asOrderHom z.1).monotone h⟩
  naturality _ _ _ := rfl

/-- The homotopy of `Δ[p] × Y` from the retraction to `{0} × Y` to the identity. -/
def productContraction (p : ℕ) (Y : SSet.{0}) :
    ((Δ[p] ⊗ Y : SSet.{0}) ⊗ Δ[1] : SSet.{0}) ⟶ (Δ[p] ⊗ Y : SSet.{0}) where
  app m := ↾fun z ↦ ((vertexContraction p).app m (z.1.1, z.2), z.1.2)
  naturality _ _ _ := rfl

theorem productContraction_mem_horn {p n : ℕ}
    (z : ((Δ[p + 1] ⊗ Y : SSet.{0}) ⊗ Δ[1] : SSet.{0}) _⦋n⦌)
    (hz : z.1 ∈ (hornSub D (p + 1)).obj (op ⦋n⦌)) :
    (productContraction (p + 1) Y).app _ z ∈ (hornSub D (p + 1)).obj (op ⦋n⦌) := by
  refine mem_hornSub.2 ((mem_hornSub.1 hz).imp (fun h ↦ ?_) id)
  rw [mem_horn_iff_notMem_range] at h ⊢
  obtain ⟨j, hj, h⟩ := h
  refine ⟨j, hj, ?_⟩
  rintro ⟨i, hi⟩
  have hi' : (if stdSimplex.asOrderHom z.2 i = 0 then 0 else
      stdSimplex.asOrderHom z.1.1 i) = j := hi
  split_ifs at hi' with h₁
  · exact hj hi'.symm
  · exact h ⟨i, hi'⟩

/-- **The pair `(Δ[p + 1], Λ) × (Y, D)` is acyclic**, where `Λ` is the union of the faces that
contain the vertex `0`. -/
theorem isRelCobd_horn {p n : ℕ} {φ : (Δ[p + 1] ⊗ Y : SSet.{0}) _⦋n⦌ → k}
    (h : VanishesOn (hornSub D (p + 1)) φ) (hd : simplexCobd _ n φ = 0) :
    IsRelCobd (hornSub D (p + 1)) φ := by
  let H : (Δ[p + 1] ⊗ Y : SSet.{0}) ⊗ Δ[1] ⟶ (Δ[p + 1] ⊗ Y : SSet.{0}) :=
    productContraction (p + 1) Y
  let g : (Δ[p + 1] ⊗ Y : SSet.{0}) ⟶ (Δ[p + 1] ⊗ Y : SSet.{0}) := SSet.ι₀ ≫ H
  have h₁ : SSet.ι₁ ≫ H = 𝟙 _ := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    induction m with | _ m
    induction m using SimplexCategory.rec with | _ m
    refine Prod.ext (stdSimplex.ext _ _ fun i ↦ ?_) ?_
    · exact ite_eq_right (t := (0 : Fin (p + 1 + 1))) (show (1 : Fin 2) ≠ 0 by decide)
    · rfl
  refine isRelCobd_of_contraction (SSet.Homotopy.mk' H (f := g) rfl h₁) (fun m σ ↦ ?_)
    (fun m z ↦ productContraction_mem_horn z) h hd
  refine mem_hornSub.2 (Or.inl ?_)
  rw [mem_horn_iff_notMem_range]
  refine ⟨Fin.last _, Fin.last_pos.ne', ?_⟩
  rintro ⟨i, hi⟩
  exact Fin.last_pos.ne' (hi.symm.trans rfl)

/-! ### Cocycles and their values -/

theorem hornSub_le_boxSub (p : ℕ) : hornSub D (p + 1) ≤ boxSub D (p + 1) := by
  rintro ⟨m⟩ z hz
  refine Or.imp (fun h ↦ ?_) id hz
  induction m using SimplexCategory.rec with | _ m
  obtain ⟨j, -, h⟩ := (mem_horn_iff_notMem_range _ _).1 h
  exact (mem_boundary_iff_notMem_range _).2 ⟨j, h⟩

/-- The value of a cochain that vanishes on `Δ[p] × D` vanishes on `D`. -/
theorem VanishesOn.shuffleValue {p q n : ℕ} (h : p + q = n)
    {φ : (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌ → k}
    (hφ : VanishesOn (D.preimage (CartesianMonoidalCategory.snd _ _)) φ) :
    VanishesOn D (shuffleValue p q n h φ) := fun f hf ↦
  chainEval_eq_zero (fun z ↦ hφ _ (by
    change (SSet.yonedaEquiv.symm f).app _ z.2 ∈ D.obj _
    exact D.map _ hf)) _

theorem VanishesOn.of_box {p n : ℕ} {φ : (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌ → k}
    (h : VanishesOn (boxSub D p) φ) :
    VanishesOn (D.preimage (CartesianMonoidalCategory.snd _ _)) φ :=
  h.mono le_sup_right

theorem VanishesOn.of_horn {p n : ℕ} {φ : (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌ → k}
    (h : VanishesOn (hornSub D p) φ) :
    VanishesOn (D.preimage (CartesianMonoidalCategory.snd _ _)) φ :=
  h.mono le_sup_right

/-- For a cochain that vanishes on the faces that contain the vertex `0`, the value of the
coboundary agrees up to a coboundary with the value on the remaining face. -/
theorem isRelCobd_shuffleValue_cobd {p q n : ℕ} (h : p + 1 + q = n + 1)
    {w : (Δ[p + 1] ⊗ Y : SSet.{0}) _⦋n⦌ → k} (hw : VanishesOn (hornSub D (p + 1)) w) :
    IsRelCobd D (shuffleValue (p + 1) q (n + 1) h (simplexCobd _ n w) -
      shuffleValue p q n (by omega) (faceRestrict 0 w)) := by
  have hs (q' : ℕ) (h' : p + q' = n) : ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
      shuffleValue p q' n h' (faceRestrict j w) = shuffleValue p q' n h' (faceRestrict 0 w) := by
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero, Fin.val_zero, pow_zero, one_smul]
    intro j _
    rw [hw.faceRestrict_horn (Fin.succ_ne_zero j), map_zero, smul_zero]
  cases q with
  | zero =>
    rw [shuffleValue_cobd_zero, hs, sub_self]
    exact isRelCobd_zero D
  | succ q =>
    rw [shuffleValue_cobd, hs, add_sub_cancel_left]
    refine IsRelCobd.zsmul (n := q + 1) ?_ _
    exact ⟨_, hw.of_horn.shuffleValue _, rfl⟩

theorem boxSub_zero_le : boxSub D 0 ≤ D.preimage (CartesianMonoidalCategory.snd _ _) := by
  rw [boxSub, boundary_zero]
  exact sup_le (fun _ _ h ↦ h.elim) le_rfl

/-- **A cocycle of `(Δ[p], ∂Δ[p]) × (Y, D)` is a coboundary if its value is a coboundary.** -/
theorem isRelCobd_of_shuffleValue (p : ℕ) : ∀ {q n : ℕ} (h : p + q = n)
    {x : (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌ → k}, VanishesOn (boxSub D p) x → simplexCobd _ n x = 0 →
      IsRelCobd D (shuffleValue p q n h x) → IsRelCobd (boxSub D p) x := by
  induction p with
  | zero =>
    intro q n h x _ _ hv
    obtain rfl : q = n := by omega
    have hx : x = shuffleValue 0 q q h x ∘
        (CartesianMonoidalCategory.snd (Δ[0] : SSet.{0}) Y).app (op ⦋q⦌) := by
      funext z
      refine Eq.trans ?_ (shuffleValue_zero_left q h x _).symm
      exact congrArg x (Prod.ext (stdSimplex.ext _ _ fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _) rfl)
    rw [hx]
    exact hv.comp _ boxSub_zero_le
  | succ p ih =>
    intro q n h x hx hd hv
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨w, hw, rfl⟩ := isRelCobd_horn (hx.mono (hornSub_le_boxSub p)) hd
    have h₁ : simplexCobd _ n (faceRestrict 0 w) = 0 := by
      rw [simplexCobd_faceRestrict, hx.faceRestrict_box]
    have h₂ : IsRelCobd D (shuffleValue p q n (by omega) (faceRestrict 0 w)) := by
      have h₃ := hv.sub (isRelCobd_shuffleValue_cobd h hw)
      rwa [sub_sub_cancel] at h₃
    have h₃ := ih (by omega) hw.faceRestrict_zero h₁ h₂
    cases n with
    | zero => exact ⟨w, vanishesOn_box_of_horn hw h₃, rfl⟩
    | succ n =>
      obtain ⟨u, hu, hu'⟩ := h₃
      refine ⟨w - simplexCobd _ n (faceExtend u), vanishesOn_box_of_horn
        (hw.sub (vanishesOn_faceExtend hu).cobd) ?_, ?_⟩
      · change faceRestrict 0 w - faceRestrict 0 (simplexCobd _ n (faceExtend u)) = 0
        rw [← simplexCobd_faceRestrict, faceRestrict_faceExtend, hu', sub_self]
      · rw [map_sub, simplexCobd_simplexCobd, sub_zero]

/-- **Every cocycle of `(Y, D)` is, up to a coboundary, the value of a cocycle of
`(Δ[p], ∂Δ[p]) × (Y, D)`.** -/
theorem exists_shuffleValue (p : ℕ) : ∀ {q n : ℕ} (h : p + q = n) {z : Y _⦋q⦌ → k},
    VanishesOn D z → simplexCobd _ q z = 0 → ∃ x : (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌ → k,
      VanishesOn (boxSub D p) x ∧ simplexCobd _ n x = 0 ∧
        IsRelCobd D (shuffleValue p q n h x - z) := by
  induction p with
  | zero =>
    intro q n h z hz hd
    obtain rfl : q = n := by omega
    refine ⟨z ∘ (CartesianMonoidalCategory.snd (Δ[0] : SSet.{0}) Y).app (op ⦋q⦌),
      fun σ hσ ↦ hz _ (boxSub_zero_le _ hσ), ?_, ?_⟩
    · rw [simplexCobd_comp, hd]
      rfl
    · convert isRelCobd_zero D (k := k) (n := q) using 1
      rw [sub_eq_zero]
      exact funext fun f ↦ shuffleValue_zero_left q h _ f
  | succ p ih =>
    intro q n h z hz hd
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨y, hy, hdy, hv⟩ := ih (show p + q = n by omega) hz hd
    have hw := vanishesOn_faceExtend hy
    refine ⟨simplexCobd _ n (faceExtend y), vanishesOn_box_of_horn hw.cobd ?_,
      simplexCobd_simplexCobd _, ?_⟩
    · rw [← simplexCobd_faceRestrict, faceRestrict_faceExtend, hdy]
    · have h₁ := isRelCobd_shuffleValue_cobd h hw
      rw [faceRestrict_faceExtend] at h₁
      have h₂ := h₁.add hv
      rwa [sub_add_sub_cancel] at h₂

/-! ### Cochains of the back faces -/

/-- The front `p`-face of a simplex `α` of `Δ[p]` is the simplex of `Δ[p]`: the first vertices of
`α` are `0, …, p`. -/
def IsFullFront {p n : ℕ} (h : p ≤ n) (α : (Δ[p] : SSet.{0}) _⦋n⦌) : Prop :=
  ∀ i : Fin (p + 1), α (Fin.castLE (Nat.succ_le_succ h) i) = i

open Classical in
/-- The function `(α, f) ↦ z (f_q)`, if the front `p`-face of `α` is the simplex of `Δ[p]`, and `0`
otherwise, where `f_q` is the back `q`-face of `f`. -/
def backCochain (p q n : ℕ) (h : p + q = n) (z : Y _⦋q⦌ → k) :
    (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌ → k := fun x ↦
  if IsFullFront (h ▸ Nat.le_add_right p q) x.1 then
    z (Y.map (SimplexCategory.subinterval p q h.le).op x.2) else 0

theorem backCochain_of_isFullFront {p q n : ℕ} (h : p + q = n) (z : Y _⦋q⦌ → k)
    {x : (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌} (hx : IsFullFront (h ▸ Nat.le_add_right p q) x.1) :
    backCochain p q n h z x = z (Y.map (SimplexCategory.subinterval p q h.le).op x.2) :=
  ite_eq_left hx

theorem backCochain_of_not {p q n : ℕ} (h : p + q = n) (z : Y _⦋q⦌ → k)
    {x : (Δ[p] ⊗ Y : SSet.{0}) _⦋n⦌} (hx : ¬ IsFullFront (h ▸ Nat.le_add_right p q) x.1) :
    backCochain p q n h z x = 0 :=
  ite_eq_right hx

theorem chainEval_prodConeChain {a b m : ℕ} (φ : (Δ[a] ⊗ Δ[b] : SSet.{0}) _⦋m + 1⦌ → k)
    (c : kk ⟶ ((Δ[a] ⊗ Δ[b] : SSet.{0}).chainComplex kk).X m) :
    chainEval φ (c ≫ stdSimplex.prodConeChain a b kk m) =
      chainEval (φ ∘ stdSimplex.prodCone) c :=
  chainEval_comp _ _ _ (fun σ ↦ by
    rw [stdSimplex.ιChainComplex_prodConeChain, chainEval_ι]; rfl) c

/-- All simplices of the shuffle product of `Δ[p + 1]` and `Δ[q]` begin with the vertex `0`. -/
theorem chainEval_shuffleChain_eq_zero {p q n : ℕ} (h : p + 1 + q = n)
    {φ : (Δ[p + 1] ⊗ Δ[q] : SSet.{0}) _⦋n⦌ → k}
    (hφ : ∀ x : (Δ[p + 1] ⊗ Δ[q] : SSet.{0}) _⦋n⦌, x.1 0 = 0 → φ x = 0) :
    chainEval φ (shuffleChain kk (p + 1) q n h) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h₀ (c : kk ⟶ ((Δ[p + 1] ⊗ Δ[q] : SSet.{0}).chainComplex kk).X n) :
      chainEval φ (c ≫ stdSimplex.prodConeChain (p + 1) q kk n) = 0 := by
    rw [chainEval_prodConeChain]
    exact chainEval_eq_zero (fun x ↦ hφ _ rfl) c
  cases q with
  | zero =>
    rw [shuffleChain_succ_zero, ← Category.assoc]
    exact h₀ _
  | succ q =>
    rw [shuffleChain_succ_succ, chainEval_add, chainEval_zsmul, ← Category.assoc, h₀,
      ← Category.assoc, h₀, smul_zero, add_zero]

theorem isFullFront_cone_iff {p n : ℕ} (h : p ≤ n) (α : (Δ[p] : SSet.{0}) _⦋n⦌) :
    IsFullFront (Nat.succ_le_succ h) (stdSimplex.cone ((stdSimplex.δ 0).app _ α)) ↔
      IsFullFront h α := by
  constructor
  · intro H i
    exact Fin.succ_injective _ (H i.succ)
  · intro H i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg Fin.succ (H i)

theorem chainEval_backCochain (p q : ℕ) : ∀ (n : ℕ) (h : p + q = n)
    (z : (Δ[q] : SSet.{0}) _⦋q⦌ → k), chainEval (backCochain p q n h z) (shuffleChain kk p q n h) =
      z (SSet.yonedaEquiv (𝟙 _)) := by
  induction p with
  | zero =>
    intro n h z
    obtain rfl : q = n := by omega
    rw [shuffleChain_zero_left kk q h (SSet.yonedaEquiv.symm (stdSimplex.const 0 0 _)), chainEval_ι]
    refine (backCochain_of_isFullFront h z fun i ↦ Subsingleton.elim (α := Fin 1) _ _).trans ?_
    refine congrArg z (stdSimplex.ext _ _ fun i ↦ rfl)
  | succ p ih =>
    intro n h z
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h₁ : chainEval (backCochain (p + 1) q (n + 1) h z)
        (shuffleChain kk p q n (by omega) ≫
          (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q] : SSet.{0})) kk).f n ≫
            stdSimplex.prodConeChain (p + 1) q kk n) = z (SSet.yonedaEquiv (𝟙 _)) := by
      rw [← Category.assoc, chainEval_prodConeChain, chainEval_map, ← ih n (by omega) z]
      refine congrArg (chainEval · _) (funext fun x ↦ ?_)
      have hiff := isFullFront_cone_iff (by omega) x.1
      by_cases hx : IsFullFront (by omega) x.1
      · refine (backCochain_of_isFullFront h z (hiff.2 hx)).trans
          (Eq.trans (congrArg z ?_) (backCochain_of_isFullFront (by omega) z hx).symm)
        refine stdSimplex.ext _ _ fun i ↦ ?_
        exact congrArg (stdSimplex.cone x.2)
          (Fin.ext (Nat.add_assoc _ p 1).symm :
            (SimplexCategory.subinterval (p + 1) q h.le).toOrderHom i =
              ((SimplexCategory.subinterval p q (by omega : p + q ≤ n)).toOrderHom i).succ)
      · exact (backCochain_of_not h z (fun h' ↦ hx (hiff.1 h'))).trans
          (backCochain_of_not (by omega) z hx).symm
    cases q with
    | zero =>
      rw [shuffleChain_succ_zero]
      exact h₁
    | succ q =>
      rw [shuffleChain_succ_succ, chainEval_add, h₁, chainEval_zsmul, ← Category.assoc,
        chainEval_prodConeChain, chainEval_map, chainEval_shuffleChain_eq_zero, smul_zero, add_zero]
      intro x hx
      refine backCochain_of_not h z fun h' ↦ ?_
      have h₂ : x.1 0 = 1 := h' 1
      rw [hx] at h₂
      exact absurd (congrArg Fin.val h₂) (by simp)

/-- **The value of the cochain `TopComb.backCochain z` is `z`.** -/
theorem shuffleValue_backCochain {p q n : ℕ} (h : p + q = n) (z : Y _⦋q⦌ → k) :
    shuffleValue p q n h (backCochain p q n h z) = z := by
  funext f
  have h₁ := chainEval_backCochain p q n h (z ∘ (SSet.yonedaEquiv.symm f).app (op ⦋q⦌))
  rw [Function.comp_apply, SSet.yonedaEquiv_symm_app_id] at h₁
  rw [shuffleValue_apply, ← h₁]
  refine congrArg (chainEval · _) (funext fun x ↦ ?_)
  by_cases hx : IsFullFront (h ▸ Nat.le_add_right p q) x.1
  · refine (backCochain_of_isFullFront h z hx).trans
      (Eq.trans ?_ (backCochain_of_isFullFront h (z ∘ _) hx).symm)
    exact congrArg z (NatTrans.naturality_apply (SSet.yonedaEquiv.symm f)
      (SimplexCategory.subinterval p q h.le).op x.2).symm
  · exact (backCochain_of_not h z hx).trans (backCochain_of_not h _ hx).symm

end TopComb
