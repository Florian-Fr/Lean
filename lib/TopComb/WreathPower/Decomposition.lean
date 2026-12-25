module

public import TopComb.WreathPower.NormalizedCochains
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

/-!
# Decomposition of simplicial vector spaces

* `WreathPower.exists_decomposition`: let `V` be a simplicial module over a field with finite
  dimensional modules `Vₘ` that are spanned by degenerate elements for all large `m`. Then `V` is a
  finite direct sum of modules of normalized cochains and of normalized cocycles of the standard
  simplices. This is the Dold–Kan theorem together with the decomposition of complexes of vector
  spaces. The statement is: there are natural maps `ρ b : V → W b` and `ι b : W b → V` with
  `∑ b, ι b ∘ ρ b = id`, where every `W b` is `normCochains F k` or `normCocycles F k`.
* `WreathPower.exactAt_hom_unit_of_degenerate`: the cohomology of the linear forms on `V` vanishes
  in the degrees beyond the dimension of `V`.
-/

noncomputable section

open Finset

namespace TopComb.WreathPower

open ReducedPower

variable {F : Type} [Field F] (V : SimplicialModule F)

/-! ### Cycles and boundaries -/

/-- The boundaries: the faces opposite to the vertex `0` of the elements with vanishing faces. -/
def mooreBoundaries (q : ℕ) : Submodule F (V.obj q) := (moore V (q + 1)).map (V.map (face q 0))

/-- The cycles: the elements all of whose faces vanish. -/
def mooreCycles : ∀ q, Submodule F (V.obj q)
  | 0 => ⊤
  | q + 1 => moore V (q + 1) ⊓ LinearMap.ker (V.map (face q 0))

variable {V}

theorem mooreCycles_le : ∀ q, mooreCycles V q ≤ moore V q
  | 0 => le_rfl
  | _ + 1 => inf_le_left

theorem mooreBoundaries_le : ∀ q, mooreBoundaries V q ≤ mooreCycles V q
  | 0 => le_top
  | q + 1 => by
    rintro _ ⟨x, hx, rfl⟩
    have h := mem_moore_succ.1 hx
    refine ⟨mem_moore_succ.2 fun i hi => ?_, LinearMap.mem_ker.2 ?_⟩
    · rw [← V.map_comp, ← Nat.add_sub_cancel (i + 1) 1,
        ← face_comp_face q (by omega : 0 < i + 1 + 1), V.map_comp, h (i + 1) (by omega), map_zero]
    · rw [← V.map_comp, ← Nat.add_sub_cancel 0 1, ← face_comp_face q (by omega : 0 < 0 + 1),
        V.map_comp, h 0 (by omega), map_zero]

variable (V) in
theorem exists_retraction {E : Type} [AddCommGroup E] [Module F E] (S : Submodule F E) :
    ∃ r : E →ₗ[F] S, ∀ x : S, r x = x := by
  obtain ⟨r, hr⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  exact ⟨r, LinearMap.congr_fun hr⟩

variable (V) in
/-- A projection to the boundaries. -/
def toBoundaries (q : ℕ) : V.obj q →ₗ[F] mooreBoundaries V q :=
  (exists_retraction (mooreBoundaries V q)).choose

theorem toBoundaries_of_mem {q : ℕ} {x : V.obj q} (hx : x ∈ mooreBoundaries V q) :
    toBoundaries V q x = ⟨x, hx⟩ :=
  (exists_retraction (mooreBoundaries V q)).choose_spec ⟨x, hx⟩

variable (V) in
/-- The homology in degree `q`. -/
abbrev MooreHomology (q : ℕ) : Type :=
  mooreCycles V q ⧸ (mooreBoundaries V q).comap (mooreCycles V q).subtype

variable (V) in
/-- An extension of the projection of the cycles to the homology. -/
def toHomology (q : ℕ) : V.obj q →ₗ[F] MooreHomology V q :=
  Submodule.mkQ _ ∘ₗ (exists_retraction (mooreCycles V q)).choose

theorem toHomology_of_mem {q : ℕ} {x : V.obj q} (hx : x ∈ mooreCycles V q) :
    toHomology V q x = Submodule.Quotient.mk ⟨x, hx⟩ :=
  congrArg (Submodule.mkQ _) ((exists_retraction (mooreCycles V q)).choose_spec ⟨x, hx⟩)

theorem toHomology_eq_zero {q : ℕ} {x : V.obj q} (hx : x ∈ mooreCycles V q) :
    toHomology V q x = 0 ↔ x ∈ mooreBoundaries V q := by
  rw [toHomology_of_mem hx, Submodule.Quotient.mk_eq_zero]
  rfl

theorem toHomology_surjective (q : ℕ) (y : MooreHomology V q) :
    ∃ x ∈ mooreCycles V q, toHomology V q x = y := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x.1, x.2, toHomology_of_mem x.2⟩

/-! ### Maps to cochains -/

/-- **The map to the normalized cochains** that belongs to a linear form which vanishes on the
degenerate elements. -/
def toNormCochains {q : ℕ} (l : V.obj q →ₗ[F] F) (hl : ∀ x ∈ degenerate V q, l x = 0) :
    SimplicialModule.Hom V (normCochains F q) where
  app m := (LinearMap.pi fun μ : Cell q m => l ∘ₗ V.map μ).codRestrict _ fun x _ hμ =>
    hl _ (map_mem_degenerate hμ x)
  naturality f x := Subtype.ext (funext fun μ => congrArg l (V.map_comp f μ x).symm)

theorem toNormCochains_apply {q m : ℕ} (l : V.obj q →ₗ[F] F) (hl : ∀ x ∈ degenerate V q, l x = 0)
    (x : V.obj m) (μ : Cell q m) : ((toNormCochains l hl).app m x).1 μ = l (V.map μ x) := rfl

/-- **The map to the normalized cocycles** that belongs to a linear form which vanishes on the
degenerate elements and on the alternating sums of faces. -/
def toNormCocycles {q : ℕ} (l : V.obj q →ₗ[F] F) (hl : ∀ x ∈ degenerate V q, l x = 0)
    (hd : ∀ x : V.obj (q + 1), l (∑ j ∈ range (q + 2), (-1 : F) ^ j • V.map (face q j) x) = 0) :
    SimplicialModule.Hom V (normCocycles F q) where
  app m := (LinearMap.pi fun μ : Cell q m => l ∘ₗ V.map μ).codRestrict _ fun x =>
    ⟨fun _ hμ => hl _ (map_mem_degenerate hμ x), LinearMap.mem_ker.2 (funext fun μ => by
      refine (cochainD_apply _ μ).trans ?_
      refine Eq.trans (sum_congr rfl fun j _ => ?_) ((map_sum l _ _).symm.trans (hd (V.map μ x)))
      rw [map_smul, ← V.map_comp]
      rfl)⟩
  naturality f x := Subtype.ext (funext fun μ => congrArg l (V.map_comp f μ x).symm)

/-! ### Cochains with vanishing faces -/

section Cochains

variable {q m : ℕ}

/-- A cell that omits a vertex `j` factors through the coface `j`. -/
theorem exists_face_comp {j : ℕ} (hj : j ≤ m + 1) {μ : Cell q (m + 1)} (h : ∀ x, (μ x).1 ≠ j) :
    ∃ ν : Cell q m, μ = (face m j).comp ν := by
  have h1 : ∀ x, (if (μ x).1 < j then (μ x).1 else (μ x).1 - 1) < m + 1 := fun x => by
    have := (μ x).2
    have := h x
    split_ifs <;> omega
  let ν : Fin (q + 1) → Fin (m + 1) := fun x => ⟨_, h1 x⟩
  have hν : ∀ x, (ν x).1 = if (μ x).1 < j then (μ x).1 else (μ x).1 - 1 := fun _ => rfl
  refine ⟨⟨ν, fun x y hxy => ?_⟩, cell_ext fun x => ?_⟩
  · have h1 : (μ x).1 ≤ (μ y).1 := μ.monotone' hxy
    have := h x
    have := h y
    rw [Fin.le_def, hν, hν]
    split_ifs <;> omega
  · have := h x
    refine Eq.trans ?_ (face_val m j (ν x)).symm
    rw [hν]
    split_ifs <;> omega

/-- A normalized cochain with vanishing faces is zero on the cells that omit a vertex `j > 0`. -/
theorem apply_eq_zero_of_mem_moore {c : (normCochains F q).obj m}
    (hc : c ∈ moore (normCochains F q) m) {μ : Cell q m} {j : ℕ} (h₀ : 0 < j) (hj : j ≤ m)
    (h : ∀ x, (μ x).1 ≠ j) : c.1 μ = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨ν, rfl⟩ := exists_face_comp hj h
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact congrFun (congrArg Subtype.val (mem_moore_succ.1 hc j (by omega))) ν

/-- **A normalized cochain with vanishing faces is zero** if it vanishes on the identity and on the
coface `0`. -/
theorem eq_zero_of_mem_moore {c : (normCochains F q).obj m} (hc : c ∈ moore (normCochains F q) m)
    (h₁ : ∀ μ : Cell q m, q = m → (∀ x, (μ x).1 = x.1) → c.1 μ = 0)
    (h₂ : ∀ μ : Cell q m, q + 1 = m → (∀ x, (μ x).1 = x.1 + 1) → c.1 μ = 0) : c = 0 := by
  refine Subtype.ext (funext fun μ => ?_)
  by_cases hμ : Function.Injective μ
  swap
  · exact c.2 μ hμ
  by_cases h : ∃ j, 0 < j ∧ j ≤ m ∧ ∀ x, (μ x).1 ≠ j
  · obtain ⟨j, h₀, hj, h⟩ := h
    exact apply_eq_zero_of_mem_moore hc h₀ hj h
  push Not at h
  have hs : StrictMono μ := μ.monotone'.strictMono_of_injective hμ
  have hle : q + 1 ≤ m + 1 := by simpa using Fintype.card_le_of_injective μ hμ
  have hge : m ≤ q + 1 := by
    have : ∀ j : Fin m, ∃ x, (μ x).1 = j.1 + 1 := fun j => h (j.1 + 1) (by omega) (by omega)
    choose g hg using this
    have hgi : Function.Injective g := fun a b hab => Fin.ext (by
      have h1 := hg a
      have h2 := hg b
      rw [hab] at h1
      omega)
    simpa using Fintype.card_le_of_injective g hgi
  have hlow : ∀ e : ℕ, (∀ x, e ≤ (μ x).1) → ∀ x : ℕ, ∀ hx : x < q + 1, x + e ≤ (μ ⟨x, hx⟩).1 := by
    intro e he x
    induction x with
    | zero => exact fun _ => (Nat.zero_add e).trans_le (he _)
    | succ x ih =>
      intro hx
      have h1 := ih (by omega)
      have h2 : (μ ⟨x, by omega⟩).1 < (μ ⟨x + 1, hx⟩).1 := hs (Fin.mk_lt_mk.2 (by omega))
      omega
  have hup : ∀ y : ℕ, ∀ hy : y < q + 1, (μ ⟨q - y, by omega⟩).1 + y ≤ m := by
    intro y
    induction y with
    | zero => intro hy; have := (μ ⟨q - 0, by omega⟩).2; omega
    | succ y ih =>
      intro hy
      have h1 := ih (by omega)
      have h2 : (μ ⟨q - (y + 1), by omega⟩).1 < (μ ⟨q - y, by omega⟩).1 :=
        hs (Fin.mk_lt_mk.2 (by omega))
      omega
  have hup' : ∀ x : Fin (q + 1), (μ x).1 + (q - x.1) ≤ m := fun x => by
    have h1 := hup (q - x.1) (by omega)
    have h2 : (⟨q - (q - x.1), by omega⟩ : Fin (q + 1)) = x := Fin.ext (by
      dsimp only
      omega)
    rwa [h2] at h1
  rcases Nat.lt_or_ge q m with h3 | h3
  · obtain rfl : m = q + 1 := by omega
    refine h₂ μ rfl fun x => ?_
    -- all vertices `j > 0` are values, so `0` is not
    have hpos : ∀ x, 1 ≤ (μ x).1 := by
      have : ∀ j : Fin (q + 1), ∃ x, (μ x).1 = j.1 + 1 := fun j => h (j.1 + 1) (by omega) (by omega)
      choose g hg using this
      have hgi : Function.Injective g := fun a b hab => Fin.ext (by
        have h1 := hg a
        have h2 := hg b
        rw [hab] at h1
        omega)
      intro x
      obtain ⟨j, rfl⟩ := Finite.injective_iff_surjective.1 hgi x
      rw [hg]
      omega
    have h4 : x.1 + 1 ≤ (μ x).1 := hlow 1 hpos x.1 x.2
    have h5 := hup' x
    omega
  · obtain rfl : q = m := by omega
    refine h₁ μ rfl fun x => ?_
    have h4 : x.1 + 0 ≤ (μ x).1 := hlow 0 (fun _ => Nat.zero_le _) x.1 x.2
    have h5 := hup' x
    omega

/-- A normalized cocycle with vanishing faces is zero if it vanishes on the identity. -/
theorem eq_zero_of_mem_moore_cocycle {c : (normCocycles F q).obj m}
    (hc : c ∈ moore (normCocycles F q) m)
    (h₁ : ∀ μ : Cell q m, q = m → (∀ x, (μ x).1 = x.1) → c.1 μ = 0) : c = 0 := by
  have hc' := hom_mem_moore (normCocyclesIncl F q) hc
  have h := eq_zero_of_mem_moore hc' h₁ ?_
  · exact Subtype.ext (congrArg (fun c : (normCochains F q).obj m => c.1) h)
  · intro μ hm hμ
    subst hm
    obtain rfl : μ = face q 0 := cell_ext fun x => by
      rw [hμ, face_val, ite_eq_right (by omega)]
    have h2 : ∑ j ∈ range (q + 2), (-1 : F) ^ j * c.1 (OrderHom.id.comp (face q j)) = 0 :=
      congrFun (LinearMap.mem_ker.1 c.2.2) OrderHom.id
    rw [sum_eq_single 0] at h2
    · rw [pow_zero, one_mul] at h2
      exact h2
    · intro j hj hj0
      rw [mem_range] at hj
      have h3 := apply_eq_zero_of_mem_moore hc' (μ := face q j) (Nat.pos_of_ne_zero hj0)
        (by omega) fun x => by rw [face_val]; split_ifs <;> omega
      exact (congrArg ((-1 : F) ^ j * ·) h3).trans (mul_zero _)
    · exact fun h => absurd (mem_range.2 (by omega)) h

end Cochains

/-! ### The decomposition -/

section Main

variable (V)

/-- The indices of the summands: bases of the boundaries and of the homology. -/
abbrev Piece : Type :=
  Σ q : ℕ, Fin (Module.finrank F (mooreBoundaries V q)) ⊕ Fin (Module.finrank F (MooreHomology V q))

/-- The summands. -/
def pieceModule : Piece V → SimplicialModule F
  | ⟨q, .inl _⟩ => normCochains F q
  | ⟨q, .inr _⟩ => normCocycles F q

/-- The product of the summands. -/
abbrev pieceProduct : SimplicialModule F where
  obj m := ∀ b, (pieceModule V b).obj m
  map f := LinearMap.pi fun b => (pieceModule V b).map f ∘ₗ LinearMap.proj b
  map_id _ := funext fun b => (pieceModule V b).map_id _
  map_comp f g _ := funext fun b => (pieceModule V b).map_comp f g _

theorem moore_pieceProduct {m : ℕ} {y : (pieceProduct V).obj m} (hy : y ∈ moore (pieceProduct V) m)
    (b : Piece V) : y b ∈ moore (pieceModule V b) m :=
  hom_mem_moore (V := pieceProduct V) (W := pieceModule V b)
    { app := fun _ => LinearMap.proj b, naturality := fun _ _ => rfl } hy

variable [∀ m, FiniteDimensional F (V.obj m)]

/-- The coordinates of the boundary part. -/
def boundaryForm (q : ℕ) (e : Fin (Module.finrank F (mooreBoundaries V q))) : V.obj q →ₗ[F] F :=
  (Module.finBasis F (mooreBoundaries V q)).coord e ∘ₗ toBoundaries V q ∘ₗ normalize V q

/-- The coordinates of the homology part. -/
def homologyForm (q : ℕ) (e : Fin (Module.finrank F (MooreHomology V q))) : V.obj q →ₗ[F] F :=
  (Module.finBasis F (MooreHomology V q)).coord e ∘ₗ toHomology V q ∘ₗ normalize V q

theorem boundaryForm_degenerate {q : ℕ} (e) (x : V.obj q) (hx : x ∈ degenerate V q) :
    boundaryForm V q e x = 0 := by
  rw [boundaryForm, LinearMap.comp_apply, LinearMap.comp_apply, normalize_of_mem_degenerate hx,
    map_zero, map_zero]

theorem homologyForm_degenerate {q : ℕ} (e) (x : V.obj q) (hx : x ∈ degenerate V q) :
    homologyForm V q e x = 0 := by
  rw [homologyForm, LinearMap.comp_apply, LinearMap.comp_apply, normalize_of_mem_degenerate hx,
    map_zero, map_zero]

theorem homologyForm_boundary {q : ℕ} (e) (x : V.obj (q + 1)) :
    homologyForm V q e (∑ j ∈ range (q + 2), (-1 : F) ^ j • V.map (face q j) x) = 0 := by
  let D : V.obj (q + 1) →ₗ[F] V.obj q := ∑ j ∈ range (q + 2), (-1 : F) ^ j • V.map (face q j)
  have hD : ∀ x, D x = ∑ j ∈ range (q + 2), (-1 : F) ^ j • V.map (face q j) x := fun x =>
    LinearMap.sum_apply _ _ _
  rw [← hD, ← sub_add_cancel x (normalize V (q + 1) x), map_add, map_add]
  have h1 : homologyForm V q e (D (x - normalize V (q + 1) x)) = 0 := by
    rw [hD]
    exact homologyForm_degenerate V e _ (sum_face_mem_degenerate (sub_normalize_mem x))
  have hn := normalize_mem_moore x
  have h2 : D (normalize V (q + 1) x) = V.map (face q 0) (normalize V (q + 1) x) := by
    rw [hD, sum_range_succ', pow_zero, one_smul, sum_eq_zero, zero_add]
    intro j hj
    rw [mem_moore_succ.1 hn j (by rw [mem_range] at hj; omega), smul_zero]
  have h3 : V.map (face q 0) (normalize V (q + 1) x) ∈ mooreBoundaries V q := ⟨_, hn, rfl⟩
  have h4 := mooreBoundaries_le q h3
  rw [h1, zero_add, h2, homologyForm, LinearMap.comp_apply, LinearMap.comp_apply,
    normalize_of_mem_moore (mooreCycles_le q h4), (toHomology_eq_zero h4).2 h3, map_zero]

/-- The map to a summand. -/
def toPiece : ∀ b : Piece V, SimplicialModule.Hom V (pieceModule V b)
  | ⟨q, .inl e⟩ => toNormCochains (boundaryForm V q e) (boundaryForm_degenerate V e)
  | ⟨q, .inr e⟩ => toNormCocycles (homologyForm V q e) (homologyForm_degenerate V e)
      (homologyForm_boundary V e)

/-- The map to the product of the summands. -/
def toPieces : SimplicialModule.Hom V (pieceProduct V) where
  app m := LinearMap.pi fun b => (toPiece V b).app m
  naturality f x := funext fun b => (toPiece V b).naturality f x

theorem toPiece_inl {q m : ℕ} (e) (x : V.obj m) (μ : Cell q m) :
    ((toPiece V ⟨q, .inl e⟩).app m x : (normCochains F q).obj m).1 μ =
      (Module.finBasis F (mooreBoundaries V q)).repr
        (toBoundaries V q (normalize V q (V.map μ x))) e := rfl

theorem toPiece_inr {q m : ℕ} (e) (x : V.obj m) (μ : Cell q m) :
    ((toPiece V ⟨q, .inr e⟩).app m x : (normCocycles F q).obj m).1 μ =
      (Module.finBasis F (MooreHomology V q)).repr
        (toHomology V q (normalize V q (V.map μ x))) e := rfl

/-- The map to the summands is injective on the elements with vanishing faces. -/
theorem toPieces_injective_moore {m : ℕ} {x : V.obj m} (hx : x ∈ moore V m)
    (h : (toPieces V).app m x = 0) : x = 0 := by
  have hB : toBoundaries V m x = 0 := by
    refine (Module.finBasis F (mooreBoundaries V m)).ext_elem fun e => ?_
    have h1 := congrFun (congrArg Subtype.val (congrFun h ⟨m, .inl e⟩)) OrderHom.id
    refine Eq.trans ?_ (h1.trans (by rw [map_zero]; rfl))
    refine Eq.trans ?_ (toPiece_inl V e x OrderHom.id).symm
    rw [V.map_id, normalize_of_mem_moore hx]
  have hH : toHomology V m x = 0 := by
    refine (Module.finBasis F (MooreHomology V m)).ext_elem fun e => ?_
    have h1 := congrFun (congrArg Subtype.val (congrFun h ⟨m, .inr e⟩)) OrderHom.id
    refine Eq.trans ?_ (h1.trans (by rw [map_zero]; rfl))
    refine Eq.trans ?_ (toPiece_inr V e x OrderHom.id).symm
    rw [V.map_id, normalize_of_mem_moore hx]
  have hZ : x ∈ mooreCycles V m := by
    cases m with
    | zero => exact Submodule.mem_top
    | succ m =>
      refine ⟨hx, LinearMap.mem_ker.2 ?_⟩
      have h3 : V.map (face m 0) x ∈ mooreBoundaries V m := ⟨x, hx, rfl⟩
      have h4 : toBoundaries V m (V.map (face m 0) x) = 0 := by
        refine (Module.finBasis F (mooreBoundaries V m)).ext_elem fun e => ?_
        have h1 := congrFun (congrArg Subtype.val (congrFun h ⟨m, .inl e⟩)) (face m 0)
        refine Eq.trans ?_ (h1.trans (by rw [map_zero]; rfl))
        refine Eq.trans ?_ (toPiece_inl V e x (face m 0)).symm
        rw [normalize_of_mem_moore (mooreCycles_le m (mooreBoundaries_le m h3))]
      rw [toBoundaries_of_mem h3] at h4
      exact congrArg Subtype.val h4
  have hx' := (toHomology_eq_zero hZ).1 hH
  rw [toBoundaries_of_mem hx'] at hB
  exact congrArg Subtype.val hB

theorem cell_eq_id {m : ℕ} {μ : Cell m m} (h : ∀ x, (μ x).1 = x.1) : μ = OrderHom.id :=
  cell_ext h

theorem cell_eq_face {m : ℕ} {μ : Cell m (m + 1)} (h : ∀ x, (μ x).1 = x.1 + 1) : μ = face m 0 :=
  cell_ext fun x => by rw [h, face_val, ite_eq_right (by omega)]

omit [∀ m, FiniteDimensional F (V.obj m)] in
theorem map_eq_zero_of_mem_mooreCycles {l m : ℕ} {z : V.obj m} (hz : z ∈ mooreCycles V m)
    {μ : Cell l m} (hl : l + 1 = m) (hμ : ∀ x, (μ x).1 = x.1 + 1) : V.map μ z = 0 := by
  subst hl
  rw [cell_eq_face hμ]
  exact LinearMap.mem_ker.1 hz.2

/-- There is an element with vanishing faces whose boundary has given coordinates. -/
theorem exists_boundary_coordinates {m : ℕ} (y : (pieceProduct V).obj m) :
    ∃ x ∈ moore V m, ∀ (l : ℕ) (μ : Cell l m), l + 1 = m → (∀ x, (μ x).1 = x.1 + 1) → ∀ e,
      (Module.finBasis F (mooreBoundaries V l)).repr
        (toBoundaries V l (normalize V l (V.map μ x))) e =
          (y ⟨l, .inl e⟩ : (normCochains F l).obj m).1 μ := by
  cases m with
  | zero => exact ⟨0, Submodule.zero_mem _, fun l _ hl => by omega⟩
  | succ m =>
    let b : mooreBoundaries V m := ∑ e,
      ((y ⟨m, .inl e⟩ : (normCochains F m).obj (m + 1)).1 (face m 0)) •
        Module.finBasis F (mooreBoundaries V m) e
    obtain ⟨x, hx, hxb⟩ := b.2
    refine ⟨x, hx, fun l μ hl hμ e => ?_⟩
    obtain rfl : l = m := by omega
    rw [cell_eq_face hμ, hxb, normalize_of_mem_moore (mooreCycles_le l (mooreBoundaries_le l b.2)),
      toBoundaries_of_mem b.2, Subtype.coe_eta, Module.Basis.repr_sum_self]

/-- The map to the summands is surjective on the elements with vanishing faces. -/
theorem toPieces_surjective_moore {m : ℕ} {y : (pieceProduct V).obj m}
    (hy : y ∈ moore (pieceProduct V) m) : ∃ x, (toPieces V).app m x = y := by
  obtain ⟨a, ha⟩ : ∃ a : mooreBoundaries V m, ∀ e,
      (Module.finBasis F (mooreBoundaries V m)).repr a e =
        (y ⟨m, .inl e⟩ : (normCochains F m).obj m).1 OrderHom.id :=
    ⟨∑ e, ((y ⟨m, .inl e⟩ : (normCochains F m).obj m).1 OrderHom.id) •
      Module.finBasis F (mooreBoundaries V m) e, fun e => by rw [Module.Basis.repr_sum_self]⟩
  obtain ⟨c, hc⟩ : ∃ c : MooreHomology V m, ∀ e,
      (Module.finBasis F (MooreHomology V m)).repr c e =
        (y ⟨m, .inr e⟩ : (normCocycles F m).obj m).1 OrderHom.id :=
    ⟨∑ e, ((y ⟨m, .inr e⟩ : (normCocycles F m).obj m).1 OrderHom.id) •
      Module.finBasis F (MooreHomology V m) e, fun e => by rw [Module.Basis.repr_sum_self]⟩
  obtain ⟨x₁, hx₁, h₁⟩ := exists_boundary_coordinates V y
  obtain ⟨x₂, hx₂, h₂⟩ := toHomology_surjective m (c - toHomology V m x₁)
  obtain ⟨x₃, hx₃, h₃⟩ : ∃ x₃, ∃ h : x₃ ∈ mooreBoundaries V m,
      (⟨x₃, h⟩ : mooreBoundaries V m) = a - toBoundaries V m (x₁ + x₂) :=
    ⟨_, Subtype.property _, Subtype.coe_eta _ _⟩
  have hxm : x₁ + x₂ + x₃ ∈ moore V m := Submodule.add_mem _ (Submodule.add_mem _ hx₁
    (mooreCycles_le m hx₂)) (mooreCycles_le m (mooreBoundaries_le m hx₃))
  have hA : toBoundaries V m (normalize V m (x₁ + x₂ + x₃)) = a := by
    rw [normalize_of_mem_moore hxm, map_add, toBoundaries_of_mem hx₃, h₃, add_sub_cancel]
  have hC : toHomology V m (normalize V m (x₁ + x₂ + x₃)) = c := by
    rw [normalize_of_mem_moore hxm, map_add, map_add,
      (toHomology_eq_zero (mooreBoundaries_le m hx₃)).2 hx₃, h₂, add_zero, add_sub_cancel]
  have hB : ∀ (l : ℕ) (μ : Cell l m), l + 1 = m → (∀ x, (μ x).1 = x.1 + 1) →
      V.map μ (x₁ + x₂ + x₃) = V.map μ x₁ := fun l μ hl hμ => by
    rw [map_add, map_add, map_eq_zero_of_mem_mooreCycles V hx₂ hl hμ,
      map_eq_zero_of_mem_mooreCycles V (mooreBoundaries_le m hx₃) hl hμ, add_zero, add_zero]
  generalize x₁ + x₂ + x₃ = x at hxm hA hC hB
  refine ⟨x, sub_eq_zero.1 (funext fun b => ?_)⟩
  have hb := moore_pieceProduct V (Submodule.sub_mem _ (hom_mem_moore (toPieces V) hxm) hy) b
  obtain ⟨q, e | e⟩ := b
  · refine eq_zero_of_mem_moore (q := q) hb (fun μ hm hμ => ?_) fun μ hm hμ => ?_
    · refine sub_eq_zero.2 ((toPiece_inl V e x μ).trans ?_)
      subst hm
      rw [cell_eq_id hμ, V.map_id, hA, ha]
    · refine sub_eq_zero.2 ((toPiece_inl V e x μ).trans ?_)
      rw [hB q μ hm hμ]
      exact h₁ q μ hm hμ e
  · refine eq_zero_of_mem_moore_cocycle (q := q) hb fun μ hm hμ => ?_
    refine sub_eq_zero.2 ((toPiece_inr V e x μ).trans ?_)
    subst hm
    rw [cell_eq_id hμ, V.map_id, hC, hc]

theorem bijective_toPieces (m : ℕ) : Function.Bijective ((toPieces V).app m) :=
  bijective_of_bijective_moore (toPieces V) (fun _ _ hx h => toPieces_injective_moore V hx h)
    (fun _ _ hy => toPieces_surjective_moore V hy) m

/-- **The decomposition of simplicial vector spaces.** Let `V` be a simplicial module over a field
with finite dimensional modules which are spanned by degenerate elements in the degrees beyond `L`.
Then `V` is a finite direct sum of modules of normalized cochains of degree `q ≤ L` and of modules
of normalized cocycles of degree `q ≤ L` of the standard simplices. -/
theorem exists_decomposition {L : ℕ} (hL : ∀ m, L < m → degenerate V m = ⊤) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (W : β → SimplicialModule F)
      (ι : ∀ b, SimplicialModule.Hom (W b) V) (ρ : ∀ b, SimplicialModule.Hom V (W b)),
      (∀ b, ∃ q ≤ L, W b = normCochains F q ∨ W b = normCocycles F q) ∧
        ∀ (m : ℕ) (x : V.obj m), ∑ b, (ι b).app m ((ρ b).app m x) = x := by
  classical
  have h0 : ∀ q, L < q → moore V q = ⊥ := fun q hq => (Submodule.eq_bot_iff _).2 fun x hx => by
    rw [← normalize_of_mem_moore hx]
    exact normalize_of_mem_degenerate (hL q hq ▸ Submodule.mem_top)
  have hq : ∀ b : Piece V, b.1 ≤ L := by
    rintro ⟨q, e⟩
    by_contra hc
    change ¬ q ≤ L at hc
    have h1 : mooreCycles V q = ⊥ := le_bot_iff.1 ((mooreCycles_le q).trans (h0 q (by omega)).le)
    have h2 : mooreBoundaries V q = ⊥ := le_bot_iff.1 ((mooreBoundaries_le q).trans h1.le)
    rcases e with e | e
    · have h3 : Module.finrank F (mooreBoundaries V q) = 0 := by rw [h2, finrank_bot]
      have := e.2
      omega
    · have h3 : Subsingleton (mooreCycles V q) := by rw [h1]; infer_instance
      have h4 : Module.finrank F (MooreHomology V q) = 0 := Module.finrank_zero_of_subsingleton
      have := e.2
      omega
  have hfin : Finite (Piece V) := by
    refine Finite.of_injective (β := Σ q : Fin (L + 1),
      Fin (Module.finrank F (mooreBoundaries V q)) ⊕
        Fin (Module.finrank F (MooreHomology V q)))
      (fun b => ⟨⟨b.1, by have := hq b; omega⟩, b.2⟩) ?_
    rintro ⟨q, e⟩ ⟨q', e'⟩ h
    obtain rfl : q = q' := congrArg (fun z => z.1.1) h
    simpa using h
  let _ : Fintype (Piece V) := Fintype.ofFinite _
  let E : ∀ m, V.obj m ≃ₗ[F] (pieceProduct V).obj m := fun m =>
    LinearEquiv.ofBijective ((toPieces V).app m) (bijective_toPieces V m)
  refine ⟨Piece V, inferInstance, inferInstance, pieceModule V, fun b =>
    { app := fun m => (E m).symm.toLinearMap ∘ₗ
        LinearMap.single F (fun b => (pieceModule V b).obj m) b
      naturality := fun {m n} f x => ?_ }, toPiece V, fun b => ⟨b.1, hq b, ?_⟩, fun m x => ?_⟩
  · refine (E m).injective ((LinearEquiv.apply_symm_apply _ _).trans ?_)
    refine Eq.trans ?_ ((toPieces V).naturality f _).symm
    have h1 : (toPieces V).app n ((E n).symm (Pi.single b x)) = Pi.single b x :=
      LinearEquiv.apply_symm_apply (E n) _
    refine Eq.trans ?_ (congrArg ((pieceProduct V).map f) h1).symm
    funext b'
    rcases eq_or_ne b' b with rfl | h
    · refine (Pi.single_eq_same (M := fun b => (pieceModule V b).obj m) _ _).trans ?_
      exact congrArg ((pieceModule V b').map f)
        (Pi.single_eq_same (M := fun b => (pieceModule V b).obj n) _ _).symm
    · refine (Pi.single_eq_of_ne (M := fun b => (pieceModule V b).obj m) h _).trans ?_
      exact ((congrArg ((pieceModule V b').map f)
        (Pi.single_eq_of_ne (M := fun b => (pieceModule V b).obj n) h _)).trans (map_zero _)).symm
  · obtain ⟨q, e | e⟩ := b
    · exact .inl rfl
    · exact .inr rfl
  · refine (E m).injective ?_
    rw [map_sum]
    refine Eq.trans (sum_congr rfl fun b _ => LinearEquiv.apply_symm_apply (E m) _) ?_
    exact Finset.univ_sum_single ((toPieces V).app m x)

/-- **Vanishing beyond the dimension**: if the modules `Vₘ` are spanned by degenerate elements for
`m > L`, then the cohomology of the linear forms on `V` vanishes in these degrees. -/
theorem exactAt_hom_unit_of_degenerate {L : ℕ} (hL : ∀ m, L < m → degenerate V m = ⊤) {m : ℕ}
    (hm : L < m) : (hom V (CosimplicialModule.unit F)).ExactAt m := by
  obtain ⟨β, _, _, W, ι, ρ, hW, h⟩ := exists_decomposition V hL
  intro φ hφ
  have h1 : φ = ∑ b, (homPull (ρ b) (CosimplicialModule.unit F)).app m
      ((homPull (ι b) (CosimplicialModule.unit F)).app m φ) := by
    refine LinearMap.ext fun x => ?_
    refine Eq.trans ?_ (LinearMap.sum_apply _ _ _).symm
    exact (congrArg (φ : V.obj m →ₗ[F] F) (h m x).symm).trans (map_sum _ _ _)
  rw [h1]
  refine Submodule.sum_mem _ fun b _ => (homPull (ρ b) _).app_mem_cob ?_
  have hc : (hom (W b) (CosimplicialModule.unit F)).d m
      ((homPull (ι b) (CosimplicialModule.unit F)).app m φ) = 0 := by
    rw [← CosimplicialModule.Hom.app_d, hφ, map_zero]
  obtain ⟨q, hq, hb | hb⟩ := hW b
  · revert hc
    generalize (homPull (ι b) (CosimplicialModule.unit F)).app m φ = ψ
    revert ψ
    rw [hb]
    exact fun ψ hψ => exactAt_hom_normCochains q _ m ψ hψ
  · revert hc
    generalize (homPull (ι b) (CosimplicialModule.unit F)).app m φ = ψ
    revert ψ
    rw [hb]
    exact fun ψ hψ => (concentrated_hom_normCocycles CosimplicialModule.concentrated_unit q).exactAt
      m (by omega) ψ hψ

end Main

end TopComb.WreathPower
