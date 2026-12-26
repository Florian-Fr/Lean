module

public import TopComb.OrientedMatroid.UnderlyingMatroid
public import PaperLib.Order.SpecialMatching.Basic
public import Mathlib.Order.Grade
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Order.SuccPred.Nat
import Mathlib.Order.Atoms.Finite
import Mathlib.Order.Preorder.Finite

/-!
# The poset of covectors

The covectors of an oriented matroid with the conformal order form a poset with least element `0`,
and with an additional greatest element it is the big face lattice of the oriented matroid. For the
oriented matroid of a central hyperplane arrangement this is the poset of the faces of the
arrangement.

## Main definitions

* `OrientedMatroid.Covector M`: the type of the covectors with the conformal order, a graded poset
  with least element `0`.
* `OrientedMatroid.FaceLattice M`: the big face lattice, `WithTop M.Covector`, with the grading by
  `corank` and `M.rank + 1` for the greatest element.
* `OrientedMatroid.topes M`: the topes, which are the maximal covectors.

## Main results

* `OrientedMatroid.corank_eq_of_covBy`: the poset of covectors is graded, and the rank of a covector
  is the rank of `M` minus the rank of its zero set. All maximal chains of `M.Covector` have the
  length `M.rank`.
* `OrientedMatroid.exists_facet`: if `X` is a face of `T` and of `R`, and some element separates `T`
  from `R`, then `T` has a facet that contains `X` and lies in a separating hyperplane.
* `OrientedMatroid.isThinPoset_faceLattice`: **the big face lattice is thin**: every interval of
  length two has exactly four elements.
* `OrientedMatroid.mem_topes_iff_isMax`, `OrientedMatroid.mem_topes_iff_corank`: characterizations
  of the topes.

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
* J. Folkman, J. Lawrence, *Oriented matroids*, J. Combin. Theory Ser. B 25 (1978), 199–236.
-/

@[expose] public section

namespace TopComb

namespace OrientedMatroid

open SignVector

variable {E : Type*} {M : OrientedMatroid E} {X Y Z T R G : E → SignType} {e f : E}

/-! ### The poset -/

/-- The covectors of an oriented matroid as a type, with the conformal order. -/
@[ext]
structure Covector (M : OrientedMatroid E) where
  /-- The sign vector. -/
  val : E → SignType
  /-- It is a covector of `M`. -/
  mem : val ∈ M.covectors

namespace Covector

instance : PartialOrder M.Covector where
  le X Y := X.1 ≤ₛ Y.1
  le_refl X := Conforms.refl X.1
  le_trans _ _ _ h h' := h.trans h'
  le_antisymm _ _ h h' := Covector.ext (h.antisymm h')

theorem le_iff {X Y : M.Covector} : X ≤ Y ↔ X.1 ≤ₛ Y.1 := Iff.rfl

theorem lt_iff {X Y : M.Covector} : X < Y ↔ X.1 ≤ₛ Y.1 ∧ X.1 ≠ Y.1 := by
  rw [lt_iff_le_and_ne, le_iff, Ne, Ne, Covector.ext_iff]

instance : OrderBot M.Covector where
  bot := ⟨0, M.zero_mem⟩
  bot_le X := zero_conforms X.1

@[simp]
theorem coe_bot : (⊥ : M.Covector).1 = 0 := rfl

theorem ne_bot_iff {X : M.Covector} : X ≠ ⊥ ↔ X.1 ≠ 0 := by
  rw [Ne, Ne, Covector.ext_iff, coe_bot]

instance [Finite E] : Finite M.Covector :=
  Finite.of_injective Covector.val fun _ _ => Covector.ext

end Covector

/-! ### The grading -/

section Finite

variable [Finite E]

theorem corank_le_rank (M : OrientedMatroid E) (X : E → SignType) : M.corank X ≤ M.rank :=
  Nat.sub_le _ _

/-- The corank is strictly monotone. -/
theorem corank_lt (hY : Y ∈ M.covectors) (h : X ≤ₛ Y) (hne : X ≠ Y) : M.corank X < M.corank Y := by
  have h1 := rk_zeros_lt hY (h.zeros_subset.ssubset_of_not_subset
    fun h' => hne (h.eq_of_zeros_subset h'))
  have h2 := M.corank_add_rk X
  have h3 := M.corank_add_rk Y
  omega

theorem corank_le (h : X ≤ₛ Y) : M.corank X ≤ M.corank Y := by
  have h1 := M.rk_mono h.zeros_subset
  have h2 := M.corank_add_rk X
  have h3 := M.corank_add_rk Y
  omega

/-- If the rank of the zero set of `Z` is one more than that of `Y`, and `W` vanishes on the zeros
of `Y` and at one more zero of `Z`, then it vanishes on all zeros of `Z`. -/
theorem zeros_subset_of_corank {W : E → SignType} (hY : Y ∈ M.covectors) (hZ : Z ∈ M.covectors)
    (hW : W ∈ M.covectors) (hYZ : zeros Y ⊆ zeros Z) (hr : M.corank Y = M.corank Z + 1)
    (hYW : zeros Y ⊆ zeros W) (hYe : Y e ≠ 0) (hZe : Z e = 0) (hWe : W e = 0) :
    zeros Z ⊆ zeros W := by
  obtain ⟨U, hU, hU'⟩ := M.exists_zeros_eq_closure (insert e (zeros Y))
  have h1 : zeros U ⊆ zeros Z := fun f hf => by
    rw [hU', mem_closure_toMatroid] at hf
    exact hf Z hZ (by rintro g (rfl | hg); exacts [hZe, hYZ hg])
  have h2 : zeros U ⊆ zeros W := fun f hf => by
    rw [hU', mem_closure_toMatroid] at hf
    exact hf W hW (by rintro g (rfl | hg); exacts [hWe, hYW hg])
  have h3 : M.rk (zeros U) = M.rk (zeros Y) + 1 := by rw [hU', rk_closure, rk_insert_zeros hY hYe]
  have h4 := M.corank_add_rk Y
  have h5 := M.corank_add_rk Z
  have h6 : ¬zeros U ⊂ zeros Z := fun h => by
    have := rk_zeros_lt hU h
    omega
  rwa [← (h1.eq_or_ssubset.resolve_right h6)]

/-- **The poset of covectors is graded**: if `Y` covers `X`, then the zero set of `X` covers the
zero set of `Y` in the lattice of flats. -/
theorem corank_eq_of_covBy {X Y : M.Covector} (h : X ⋖ Y) : M.corank Y.1 = M.corank X.1 + 1 := by
  obtain ⟨hle, hne⟩ := Covector.lt_iff.mp h.1
  have h0 : ¬zeros X.1 ⊆ zeros Y.1 := fun h' => hne (hle.eq_of_zeros_subset h')
  obtain ⟨e, heX, heY⟩ := Set.not_subset.mp h0
  obtain ⟨U, hU, hU'⟩ := M.exists_zeros_eq_closure (insert e (zeros Y.1))
  have hYU : zeros Y.1 ⊆ zeros U := fun f hf => hU' ▸
    M.toMatroid.subset_closure _ (Set.subset_univ _) (Or.inr hf)
  have heU : U e = 0 := by
    have : e ∈ zeros U := hU' ▸ M.toMatroid.subset_closure _ (Set.subset_univ _) (Or.inl rfl)
    exact this
  have h1 : zeros U ⊆ zeros X.1 := fun f hf => by
    rw [hU', mem_closure_toMatroid] at hf
    exact hf X.1 X.2 (by rintro g (rfl | hg); exacts [heX, hle.zeros_subset hg])
  have h2 : zeros X.1 ⊆ zeros U := by
    by_contra hcon
    obtain ⟨g, hgX, hgU⟩ := Set.not_subset.mp hcon
    have hgY : Y.1 g ≠ 0 := fun h => hgU (hYU h)
    -- a covector with the zeros of `U`, above `X`, and opposite to `Y` at `g`
    obtain ⟨V, hV, hVU, hVg⟩ : ∃ V ∈ M.covectors, zeros V = zeros U ∧ V g = -Y.1 g := by
      rcases aux _ _ hgU hgY with h3 | h3
      · exact ⟨U, hU, rfl, h3⟩
      · exact ⟨-U, M.neg_mem hU, zeros_neg U, h3⟩
    have h4 : (X.1 ∘ₛ V) g = -Y.1 g := by rw [comp_of_eq_zero hgX, hVg]
    obtain ⟨Z, hZ, hZY, ⟨a, ha, hZa⟩, hZ0, hZc⟩ := exists_conforms_of_mem_sep Y.2
      (M.comp_mem X.2 hV) (e := g)
      (by rw [zeros_comp, hVU]; exact Set.subset_inter hle.zeros_subset hYU)
      ⟨hgY, by rw [h4, neg_neg]⟩
    have hZe : Z e ≠ 0 := fun h => (hZ0 h).elim heY fun h => h.1.elim (by
      have h5 : (X.1 ∘ₛ V) e = 0 :=
        comp_eq_zero_iff.mpr ⟨heX, (hVU.symm ▸ heU : e ∈ zeros V)⟩
      rw [h.2, h5, neg_zero])
    refine h.2 (c := ⟨Z, hZ⟩) (Covector.lt_iff.mpr ⟨hZc _ hle (conforms_comp _ _), ?_⟩)
      (Covector.lt_iff.mpr ⟨hZY, ?_⟩)
    · rintro rfl
      exact hZe heX
    · rintro rfl
      exact ha.1 hZa
  have h3 : M.rk (zeros X.1) = M.rk (zeros Y.1) + 1 := by
    rw [h2.antisymm h1, hU', rk_closure, rk_insert_zeros Y.2 heY]
  have h4 := M.corank_add_rk X.1
  have h5 := M.corank_add_rk Y.1
  omega
where
  aux : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → a = -b ∨ -a = -b := by decide

theorem covBy_iff_corank {X Y : M.Covector} : X ⋖ Y ↔ X ≤ Y ∧ M.corank Y.1 = M.corank X.1 + 1 := by
  refine ⟨fun h => ⟨h.le, corank_eq_of_covBy h⟩, fun ⟨h1, h2⟩ => ⟨h1.lt_of_ne ?_, ?_⟩⟩
  · rintro rfl
    omega
  · intro Z hXZ hZY
    have h3 := corank_lt Z.2 hXZ.le (Covector.lt_iff.mp hXZ).2
    have h4 := corank_lt Y.2 hZY.le (Covector.lt_iff.mp hZY).2
    omega

noncomputable instance : GradeMinOrder ℕ M.Covector where
  grade X := M.corank X.1
  grade_strictMono _ Y h := corank_lt Y.2 h.le (Covector.lt_iff.mp h).2
  covBy_grade _ _ h := Order.covBy_iff_add_one_eq.mpr (corank_eq_of_covBy h).symm
  isMin_grade X h := by
    have h1 : X = ⊥ := le_bot_iff.mp (h bot_le)
    rw [h1, Covector.coe_bot, corank_zero]
    exact isMin_bot

@[simp]
theorem grade_covector (X : M.Covector) : grade ℕ X = M.corank X.1 := rfl

/-- **Facets between a common face and a separating hyperplane.** Let `T` and `R` be covectors with
the same zeros, or more generally `zeros T ⊆ zeros R`, let `X` conform to both, and let `e`
separate `T` and `R`. Then `T` has a facet `Y` that contains `X` such that every element where `Y`
vanishes and `T` does not separates `T` and `R`. -/
theorem exists_facet (hT : T ∈ M.covectors) (hR : R ∈ M.covectors)
    (h0 : zeros T ⊆ zeros R) (hXT : X ≤ₛ T) (hXR : X ≤ₛ R) (he : e ∈ sep T R) :
    ∃ Y ∈ M.covectors, X ≤ₛ Y ∧ Y ≤ₛ T ∧ M.corank T = M.corank Y + 1 ∧
      zeros Y ⊆ zeros T ∪ sep T R := by
  obtain ⟨Z, hZ, hZT, ⟨a, ha, hZa⟩, hZ0, hZc⟩ := exists_conforms_of_mem_sep hT hR h0 he
  have hlt : (⟨Z, hZ⟩ : M.Covector) < ⟨T, hT⟩ :=
    Covector.lt_iff.mpr ⟨hZT, fun h => ha.1 ((show Z = T from h) ▸ hZa)⟩
  obtain ⟨Y, hZY, hYT⟩ := exists_le_covBy_of_lt hlt
  exact ⟨Y.1, Y.2, (hZc X hXT hXR).trans hZY, hYT.le, corank_eq_of_covBy hYT,
    (Conforms.zeros_subset hZY).trans hZ0⟩

/-- Two covectors that are faces of `Y`, with corank one less, are equal if they have a common zero
that is not a zero of `Y`. -/
theorem eq_of_facets (hY : Y ∈ M.covectors) (hZ : Z ∈ M.covectors) (hX : X ∈ M.covectors)
    (hXY : X ≤ₛ Y) (hZY : Z ≤ₛ Y) (hrX : M.corank Y = M.corank X + 1)
    (hrZ : M.corank Y = M.corank Z + 1) (hYe : Y e ≠ 0) (hXe : X e = 0) (hZe : Z e = 0) :
    X = Z := by
  have h1 := zeros_subset_of_corank hY hX hZ hXY.zeros_subset hrX hZY.zeros_subset hYe hXe hZe
  have h2 := zeros_subset_of_corank hY hZ hX hZY.zeros_subset hrZ hXY.zeros_subset hYe hZe hXe
  funext f
  by_cases hf : X f = 0
  · exact hf.trans (h1 hf).symm
  · rw [hXY f hf, hZY f fun h => hf (h2 h)]

/-! ### Topes -/

/-- The topes of an oriented matroid: the covectors that vanish only where all covectors vanish. -/
def topes (M : OrientedMatroid E) : Set (E → SignType) :=
  {T | T ∈ M.covectors ∧ ∀ Y ∈ M.covectors, zeros T ⊆ zeros Y}

omit [Finite E] in
theorem comp_mem_topes (hX : X ∈ M.covectors) (hT : T ∈ M.topes) : X ∘ₛ T ∈ M.topes :=
  ⟨M.comp_mem hX hT.1, fun Y hY => zeros_comp X T ▸ Set.inter_subset_right.trans (hT.2 Y hY)⟩

omit [Finite E] in
theorem neg_mem_topes (hT : T ∈ M.topes) : -T ∈ M.topes :=
  ⟨M.neg_mem hT.1, fun Y hY => (zeros_neg T).symm ▸ hT.2 Y hY⟩

omit [Finite E] in
theorem zeros_eq_of_mem_topes (hT : T ∈ M.topes) (hR : R ∈ M.topes) : zeros T = zeros R :=
  (hT.2 R hR.1).antisymm (hR.2 T hT.1)

omit [Finite E] in
/-- The topes are the maximal covectors. -/
theorem mem_topes_iff_isMax {T : M.Covector} : T.1 ∈ M.topes ↔ IsMax T := by
  constructor
  · intro h Y hY
    exact Covector.le_iff.mpr (Conforms.eq_of_zeros_subset hY (h.2 Y.1 Y.2) ▸ Conforms.refl _)
  · refine fun h => ⟨T.2, fun Y hY => ?_⟩
    have h1 := h (b := ⟨T.1 ∘ₛ Y, M.comp_mem T.2 hY⟩) (conforms_comp _ _)
    exact h1.zeros_subset.trans (zeros_comp T.1 Y ▸ Set.inter_subset_right)

/-- The topes are the covectors of the largest rank. -/
theorem mem_topes_iff_corank (hT : T ∈ M.covectors) : T ∈ M.topes ↔ M.corank T = M.rank := by
  have h2 := M.corank_add_rk T
  have h3 : M.rk ∅ = 0 := by simp [rk]
  constructor
  · intro h
    have h1 : zeros T ⊆ M.toMatroid.closure ∅ := fun e he =>
      mem_closure_toMatroid.mpr fun X hX _ => h.2 X hX he
    have h4 := (M.rk_mono h1).trans_eq (M.rk_closure ∅)
    omega
  · refine fun h => ⟨hT, fun Y hY e he => ?_⟩
    by_contra h0
    have h1 : T ≤ₛ T ∘ₛ Y := conforms_comp T Y
    have h4 := corank_lt (M.comp_mem hT hY) h1 fun h => h0 (by
      have : (T ∘ₛ Y) e = 0 := h ▸ he
      exact (comp_eq_zero_iff.mp this).2)
    have h5 := M.corank_le_rank (T ∘ₛ Y)
    omega

/-- Every covector is a face of a tope. -/
theorem exists_tope_ge (hX : X ∈ M.covectors) : ∃ T ∈ M.topes, X ≤ₛ T := by
  obtain ⟨T, hXT, hT⟩ := (Set.toFinite (Set.univ : Set M.Covector)).exists_le_maximal
    (Set.mem_univ ⟨X, hX⟩)
  exact ⟨T.1, mem_topes_iff_isMax.mpr fun Y hY => hT.2 (Set.mem_univ Y) hY, hXT⟩

theorem topes_nonempty (M : OrientedMatroid E) : M.topes.Nonempty :=
  let ⟨T, hT, _⟩ := exists_tope_ge M.zero_mem
  ⟨T, hT⟩

/-! ### Intervals of length two -/

/-- An interval of length two below a covector contains exactly two further elements. -/
theorem exists_pair_of_corank (hX : X ∈ M.covectors) (hY : Y ∈ M.covectors) (hXY : X ≤ₛ Y)
    (hr : M.corank Y = M.corank X + 2) :
    ∃ Z₁ ∈ M.covectors, ∃ Z₂ ∈ M.covectors, Z₁ ≠ Z₂ ∧
      ∀ Z ∈ M.covectors, (X ≤ₛ Z ∧ Z ≤ₛ Y ∧ X ≠ Z ∧ Z ≠ Y ↔ Z = Z₁ ∨ Z = Z₂) := by
  -- the elements in between have the rank in between
  have hrk : ∀ Z ∈ M.covectors, X ≤ₛ Z → Z ≤ₛ Y → X ≠ Z → Z ≠ Y →
      M.corank Z = M.corank X + 1 := fun Z hZ h1 h2 h3 h4 => by
    have h5 := corank_lt hZ h1 h3
    have h6 := corank_lt hY h2 h4
    omega
  have hmiss : ∀ Z ∈ M.covectors, Z ≤ₛ Y → Z ≠ Y → ∃ e, Z e = 0 ∧ Y e ≠ 0 := fun Z _ h1 h2 =>
    Set.not_subset.mp fun h => h2 (h1.eq_of_zeros_subset h)
  have hXne : X ≠ Y := by rintro rfl; omega
  -- a first element
  have hlt : (⟨X, hX⟩ : M.Covector) < ⟨Y, hY⟩ := Covector.lt_iff.mpr ⟨hXY, hXne⟩
  obtain ⟨Z₁, hXZ, hZY⟩ := exists_le_covBy_of_lt hlt
  obtain ⟨Z₁, hZ₁⟩ := Z₁
  have hr₁ : M.corank Y = M.corank Z₁ + 1 := corank_eq_of_covBy hZY
  replace hXZ : X ≤ₛ Z₁ := hXZ
  replace hZY : Z₁ ≤ₛ Y := hZY.le
  have hXZne : X ≠ Z₁ := by rintro rfl; omega
  have hZYne : Z₁ ≠ Y := by rintro rfl; omega
  -- the opposite of `Z₁` with respect to `X`
  have hV : X ∘ₛ (-Z₁) ∈ M.covectors := M.comp_mem hX (M.neg_mem hZ₁)
  have hVs : ∀ {e}, X e = 0 → (X ∘ₛ (-Z₁)) e = -Z₁ e := fun h => comp_of_eq_zero h
  have hVz : zeros (X ∘ₛ (-Z₁)) = zeros Z₁ := by
    rw [zeros_comp, zeros_neg, Set.inter_eq_right]
    exact hXZ.zeros_subset
  -- a second element
  obtain ⟨g, hgX, hgZ⟩ := Set.not_subset.mp fun h => hXZne (hXZ.eq_of_zeros_subset h)
  have hsep : ∀ {e}, e ∈ sep Y (X ∘ₛ (-Z₁)) → Z₁ e ≠ 0 := fun {e} he h => by
    have h1 : (X ∘ₛ (-Z₁)) e = 0 := (hVz ▸ h : e ∈ zeros (X ∘ₛ (-Z₁)))
    exact he.1 (by rw [he.2, h1, neg_zero])
  obtain ⟨Z₂, hZ₂, hZ₂Y, ⟨a, ha, hZ₂a⟩, hZ₂0, hc⟩ := exists_conforms_of_mem_sep hY hV (e := g)
    (hVz ▸ hZY.zeros_subset)
    ⟨hZY g hgZ ▸ hgZ, by rw [hVs hgX, neg_neg, hZY g hgZ]⟩
  have hXZ₂ : X ≤ₛ Z₂ := hc X hXY (conforms_comp _ _)
  have h12 : Z₁ ≠ Z₂ := fun h => hsep ha (h ▸ hZ₂a)
  have hZ₂Yne : Z₂ ≠ Y := fun h => ha.1 (h ▸ hZ₂a)
  have hXZ₂ne : X ≠ Z₂ := by
    obtain ⟨b, hb, hbY⟩ := hmiss Z₁ hZ₁ hZY hZYne
    rintro rfl
    exact (hZ₂0 (hXZ.zeros_subset hb)).elim hbY fun h => hsep h hb
  refine ⟨Z₁, hZ₁, Z₂, hZ₂, h12, fun Z₃ hZ₃ => ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, ?_⟩⟩
  swap
  · rintro (rfl | rfl)
    exacts [⟨hXZ, hZY, hXZne, hZYne⟩, ⟨hXZ₂, hZ₂Y, hXZ₂ne, hZ₂Yne⟩]
  by_contra! hcon
  obtain ⟨h31, h32⟩ := hcon
  have hr₂ : M.corank Y = M.corank Z₂ + 1 := by rw [hrk Z₂ hZ₂ hXZ₂ hZ₂Y hXZ₂ne hZ₂Yne, hr]
  have hr₃ : M.corank Y = M.corank Z₃ + 1 := by rw [hrk Z₃ hZ₃ h1 h2 h3 h4, hr]
  obtain ⟨e₁, he₁, he₁Y⟩ := hmiss Z₁ hZ₁ hZY hZYne
  obtain ⟨e₂, he₂, he₂Y⟩ := hmiss Z₂ hZ₂ hZ₂Y hZ₂Yne
  obtain ⟨e₃, he₃, he₃Y⟩ := hmiss Z₃ hZ₃ h2 h4
  have n12 : Z₂ e₁ ≠ 0 := fun h => h12 (eq_of_facets hY hZ₂ hZ₁ hZY hZ₂Y hr₁ hr₂ he₁Y he₁ h)
  have n13 : Z₃ e₁ ≠ 0 := fun h => h31 (eq_of_facets hY hZ₁ hZ₃ h2 hZY hr₃ hr₁ he₁Y h he₁)
  have n21 : Z₁ e₂ ≠ 0 := fun h => h12 (eq_of_facets hY hZ₂ hZ₁ hZY hZ₂Y hr₁ hr₂ he₂Y h he₂)
  have n23 : Z₃ e₂ ≠ 0 := fun h => h32 (eq_of_facets hY hZ₂ hZ₃ h2 hZ₂Y hr₃ hr₂ he₂Y h he₂)
  have n31 : Z₁ e₃ ≠ 0 := fun h => h31 (eq_of_facets hY hZ₁ hZ₃ h2 hZY hr₃ hr₁ he₃Y he₃ h)
  have n32 : Z₂ e₃ ≠ 0 := fun h => h32 (eq_of_facets hY hZ₂ hZ₃ h2 hZ₂Y hr₃ hr₂ he₃Y he₃ h)
  have x1 : X e₁ = 0 := hXZ.zeros_subset he₁
  have x2 : X e₂ = 0 := hXZ₂.zeros_subset he₂
  have x3 : X e₃ = 0 := h1.zeros_subset he₃
  have v1 : (X ∘ₛ (-Z₁)) e₁ = 0 := by rw [hVs x1, he₁, neg_zero]
  -- elimination of `e₂` between the opposite of `Z₁` and `Z₃`
  obtain ⟨W, hW, hW2, hWf⟩ := M.elim hV hZ₃ (e := e₂) ⟨by
    rw [hVs x2, hZY e₂ n21]
    exact fun h => he₂Y (by simpa using h), by rw [hVs x2, hZY e₂ n21, h2 e₂ n23]⟩
  have hW1 : W e₁ = Y e₁ := by
    rw [hWf e₁ fun h => h.1 v1, comp_of_eq_zero v1, h2 e₁ n13]
  have hW3 : W e₃ = -Y e₃ := by
    have h5 : (X ∘ₛ (-Z₁)) e₃ = -Y e₃ := by rw [hVs x3, hZY e₃ n31]
    rw [hWf e₃ fun h => (mem_sep_comm.mp h).1 he₃, comp_of_ne_zero, h5]
    rw [h5]
    exact fun h => he₃Y (by simpa using h)
  have hYW : zeros Y ⊆ zeros W := fun f hf => by
    have h5 : (X ∘ₛ (-Z₁)) f = 0 := (hVz ▸ hZY.zeros_subset hf : f ∈ zeros (X ∘ₛ (-Z₁)))
    rw [mem_zeros, hWf f fun h => h.1 h5, comp_of_eq_zero h5]
    exact h2.zeros_subset hf
  have hXW : X ≤ₛ W := fun f hf => by
    have h5 : (X ∘ₛ (-Z₁)) f = X f := comp_of_ne_zero hf
    rw [hWf f, comp_of_ne_zero (h5 ▸ hf), h5]
    intro h
    have h6 := h.2
    rw [h5, ← h1 f hf] at h6
    exact (sep_self X ▸ Set.notMem_empty f) ⟨hf, h6⟩
  -- a covector strictly between `X` and `Z₂`
  obtain ⟨U, hU, hUZ, ⟨b, hb, hUb⟩, hU0, hUc⟩ := exists_conforms_of_mem_sep hZ₂ hW (e := e₃)
    (zeros_subset_of_corank hY hZ₂ hW hZ₂Y.zeros_subset hr₂ hYW he₂Y he₂ hW2)
    ⟨n32, by rw [hW3, neg_neg, hZ₂Y e₃ n32]⟩
  have hU1 : U e₁ ≠ 0 := fun h => (hU0 h).elim n12 fun h => by
    have h5 := h.2
    rw [hW1, ← hZ₂Y e₁ n12] at h5
    exact (sep_self Z₂ ▸ Set.notMem_empty e₁) ⟨n12, h5⟩
  have h5 := corank_lt hU (hUc X hXZ₂ hXW) fun h => hU1 (h ▸ x1)
  have h6 := corank_lt hZ₂ hUZ fun h => hb.1 (h ▸ hUb)
  have h7 := hrk Z₂ hZ₂ hXZ₂ hZ₂Y hXZ₂ne hZ₂Yne
  omega

/-- A covector of corank one less than the rank is a face of exactly two topes. -/
theorem exists_pair_topes (hX : X ∈ M.covectors) (hr : M.rank = M.corank X + 1) :
    ∃ T₁ ∈ M.topes, ∃ T₂ ∈ M.topes, T₁ ≠ T₂ ∧
      ∀ T ∈ M.covectors, (X ≤ₛ T ∧ X ≠ T ↔ T = T₁ ∨ T = T₂) := by
  obtain ⟨T, hT, hXT⟩ := exists_tope_ge hX
  have hrT := (mem_topes_iff_corank hT.1).mp hT
  have hne : ∀ R ∈ M.topes, X ≠ R := by
    rintro _ hR rfl
    have := (mem_topes_iff_corank hX).mp hR
    omega
  have hT' : X ∘ₛ (-T) ∈ M.topes := comp_mem_topes hX (neg_mem_topes hT)
  obtain ⟨g, hgX, hgT⟩ := Set.not_subset.mp fun h => hne T hT (hXT.eq_of_zeros_subset h)
  have hg' : (X ∘ₛ (-T)) g = -T g := comp_of_eq_zero hgX
  refine ⟨T, hT, _, hT', fun h => ?_, fun R hR => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · rw [← h] at hg'
    exact (sep_self T ▸ Set.notMem_empty g) ⟨hgT, hg'⟩
  swap
  · rintro (rfl | rfl)
    exacts [⟨hXT, hne _ hT⟩, ⟨conforms_comp _ _, hne _ hT'⟩]
  have hR' : R ∈ M.topes := (mem_topes_iff_corank hR).mpr <| by
    have h3 := corank_lt hR h1 h2
    have h4 := M.corank_le_rank R
    omega
  by_contra! hcon
  obtain ⟨n1, n2⟩ := hcon
  have hz := zeros_eq_of_mem_topes hT hR'
  -- an element where `T` and `R` are opposite
  obtain ⟨a, ha⟩ : (sep T R).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact fun h => n1 (Conforms.eq_of_zeros_subset (conforms_of_zeros_subset hz.ge h) hz.le).symm
  -- an element where they are equal and `X` is zero
  obtain ⟨b, hbX, hbT, hb⟩ : ∃ b, X b = 0 ∧ T b ≠ 0 ∧ b ∉ sep T R := by
    by_contra! h
    refine n2 (funext fun f => ?_)
    by_cases hf : X f = 0
    · rw [comp_of_eq_zero hf]
      by_cases hTf : T f = 0
      · rw [Pi.neg_apply, hTf, neg_zero]
        exact hz.le hTf
      · rw [Pi.neg_apply, (h f hf hTf).2, neg_neg]
    · rw [comp_of_ne_zero hf, h1 f hf]
  obtain ⟨Z, hZ, hZT, ⟨c, hc, hZc⟩, hZ0, hZX⟩ := exists_conforms_of_mem_sep hT.1 hR hz.le ha
  have h3 := corank_lt hZ (hZX X hXT h1) fun h => (hZ0 (h ▸ hbX : b ∈ zeros Z)).elim hbT hb
  have h4 := corank_lt hT.1 hZT fun h => hc.1 (h ▸ hZc)
  omega

/-! ### The big face lattice -/

/-- The big face lattice of an oriented matroid: the poset of covectors with an additional greatest
element. -/
abbrev FaceLattice (M : OrientedMatroid E) : Type _ := WithTop M.Covector

/-- The rank in the big face lattice. -/
noncomputable def faceRank (M : OrientedMatroid E) : M.FaceLattice → ℕ
  | ⊤ => M.rank + 1
  | (X : M.Covector) => M.corank X.1

@[simp]
theorem faceRank_top : M.faceRank ⊤ = M.rank + 1 := rfl

@[simp]
theorem faceRank_coe (X : M.Covector) : M.faceRank X = M.corank X.1 := rfl

/-- **The big face lattice is graded**, of length `M.rank + 1`. -/
noncomputable instance : GradeOrder ℕ M.FaceLattice where
  grade := M.faceRank
  grade_strictMono X Y h := by
    induction X using WithTop.recTopCoe with
    | top => exact (not_top_lt h).elim
    | coe X =>
      induction Y using WithTop.recTopCoe with
      | top => exact Nat.lt_succ_of_le (M.corank_le_rank X.1)
      | coe Y => exact grade_strictMono (𝕆 := ℕ) (WithTop.coe_lt_coe.mp h)
  covBy_grade X Y h := by
    induction X using WithTop.recTopCoe with
    | top => exact (not_top_lt h.1).elim
    | coe X =>
      induction Y using WithTop.recTopCoe with
      | top =>
        rw [WithTop.coe_covBy_top, ← mem_topes_iff_isMax, mem_topes_iff_corank X.2] at h
        exact Order.covBy_iff_add_one_eq.mpr (by rw [faceRank_coe, h, faceRank_top])
      | coe Y => exact CovBy.grade ℕ (WithTop.coe_covBy_coe.mp h)

@[simp]
theorem grade_faceLattice (X : M.FaceLattice) : grade ℕ X = M.faceRank X := rfl

/-- **The big face lattice of an oriented matroid is thin**: every interval of length two has
exactly four elements. -/
theorem isThinPoset_faceLattice (M : OrientedMatroid E) : Order.IsThinPoset M.FaceLattice := by
  rw [Order.isThinPoset_iff_exists_Ioo_eq_pair]
  intro X Y hXY hr
  induction X using WithTop.recTopCoe with
  | top => simp [top_le_iff.mp hXY] at hr
  | coe X =>
    induction Y using WithTop.recTopCoe with
    | top =>
      obtain ⟨T₁, h₁, T₂, h₂, hne, h⟩ := exists_pair_topes X.2 (by simpa using hr)
      refine ⟨((⟨T₁, h₁.1⟩ : M.Covector) : M.FaceLattice), ((⟨T₂, h₂.1⟩ : M.Covector) :), ?_, ?_⟩
      · exact fun h => hne (congrArg Covector.val (WithTop.coe_injective h))
      · ext Z
        induction Z using WithTop.recTopCoe with
        | top => simp
        | coe Z =>
          simp only [Set.mem_Ioo, WithTop.coe_lt_coe, WithTop.coe_lt_top, and_true,
            Covector.lt_iff, h Z.1 Z.2, Set.mem_insert_iff, Set.mem_singleton_iff, WithTop.coe_inj,
            Covector.ext_iff]
    | coe Y =>
      obtain ⟨Z₁, h₁, Z₂, h₂, hne, h⟩ := exists_pair_of_corank X.2 Y.2 (WithTop.coe_le_coe.mp hXY)
        (by simpa using hr)
      refine ⟨((⟨Z₁, h₁⟩ : M.Covector) : M.FaceLattice), ((⟨Z₂, h₂⟩ : M.Covector) :), ?_, ?_⟩
      · exact fun h => hne (congrArg Covector.val (WithTop.coe_injective h))
      · ext Z
        induction Z using WithTop.recTopCoe with
        | top => simp
        | coe Z =>
          have := h Z.1 Z.2
          simp only [Set.mem_Ioo, WithTop.coe_lt_coe, Covector.lt_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff, WithTop.coe_inj, Covector.ext_iff]
          tauto

end Finite

end OrientedMatroid

end TopComb
