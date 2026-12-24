module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homeomorph.Lemmas
public import TopComb.CechBorel.InvolutionExamples.SkewInvolutions

/-!
# Maps of spheres by coordinates and disjoint unions of quotient spaces

Auxiliary results for the fixed point sets of linear actions on projective spaces.

* `TopComb.exists_sigma_map`: maps `X_j → Y` with disjoint images, which are constant exactly on
  the fibres of quotient maps `X_j → Q_j`, give an injective map of the disjoint union of the `Q_j`;
* `TopComb.placeExtend`: for the coordinates `i` with `κ i = c`, the map of the unit sphere of
  `A'ⁿ⁺¹` into the unit sphere of `Aʰ⁺¹` which takes `x` to the vector with the coordinates
  `f_i (x_i)` at these places and `0` at the others;
* `TopComb.exists_placeExtend_eq`: the vectors in the image;
* `TopComb.exists_pieces_map`: maps of disjoint unions of projective spaces;
* `TopComb.coordMap`: the map of the unit sphere of `Aʰ⁺¹` with the coordinates `f_i (x_i)`.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VII.4 (p. 388).
-/

@[expose] public section

noncomputable section

open Metric Set Topology Function

namespace TopComb

/-- **Maps of a disjoint union of quotient spaces**: let `π_j : X_j → Q_j` be quotient maps, and let
the maps `f_j : X_j → Y` have disjoint images and satisfy `f_j x = f_j x'` if and only if
`π_j x = π_j x'`. Then there is an injective map of the disjoint union of the `Q_j` into `Y` whose
image is the union of the images of the `f_j`. -/
theorem exists_sigma_map {J : Type*} {X Q : J → Type*} [∀ j, TopologicalSpace (X j)]
    [∀ j, TopologicalSpace (Q j)] {Y : Type*} [TopologicalSpace Y] {π : ∀ j, X j → Q j}
    (hπ : ∀ j, IsQuotientMap (π j)) {f : ∀ j, X j → Y} (hf : ∀ j, Continuous (f j))
    (h : ∀ j x x', f j x = f j x' ↔ π j x = π j x') (hd : ∀ j j' x x', f j x = f j' x' → j = j') :
    ∃ g : (Σ j, Q j) → Y, Continuous g ∧ Injective g ∧ range g = ⋃ j, range (f j) := by
  let g : (Σ j, Q j) → Y := fun q => f q.1 (surjInv (hπ q.1).surjective q.2)
  have hg : ∀ j x, g ⟨j, π j x⟩ = f j x := fun j x =>
    (h j _ _).2 (surjInv_eq (hπ j).surjective _)
  refine ⟨g, continuous_sigma fun j => (hπ j).continuous_iff.2 ((hf j).congr fun x =>
    (hg j x).symm), ?_, ?_⟩
  · rintro ⟨j, q⟩ ⟨j', q'⟩ hq
    obtain ⟨x, rfl⟩ := (hπ j).surjective q
    obtain ⟨x', rfl⟩ := (hπ j').surjective q'
    rw [hg, hg] at hq
    obtain rfl := hd _ _ _ _ hq
    rw [(h j x x').1 hq]
  · ext y
    simp only [mem_range, mem_iUnion]
    constructor
    · rintro ⟨⟨j, q⟩, rfl⟩
      exact ⟨j, _, rfl⟩
    · rintro ⟨j, x, rfl⟩
      exact ⟨⟨j, π j x⟩, hg j x⟩

section Coordinates

variable {A A' : Type*} [NormedAddCommGroup A] [NormedAddCommGroup A'] {K : Type*} [DecidableEq K]
  {h n : ℕ}

/-- The `n_c` places `i` with `κ i = c`, for a value `c` of `κ`, numbered by `0, …, n_c - 1`. -/
def placesEquiv (κ : Fin (h + 1) → K) (c : range κ) :
    Fin (Nat.card {i // κ i = c} - 1 + 1) ≃ {i // κ i = c.1} :=
  have : Nonempty {i // κ i = c.1} := ⟨⟨c.2.choose, c.2.choose_spec⟩⟩
  (finCongr (Nat.sub_add_cancel Nat.card_pos)).trans (Finite.equivFin _).symm

variable {κ : Fin (h + 1) → K} {c : K} (E : Fin (n + 1) ≃ {i // κ i = c})
  (f : Fin (h + 1) → A' → A)

/-- The vector with the coordinates `f_i (x_i)` at the places `i` with `κ i = c`, and `0` at the
others. -/
def placeExtendVector (x : PiLp 2 fun _ : Fin (n + 1) => A') : PiLp 2 fun _ : Fin (h + 1) => A :=
  WithLp.toLp 2 fun i => if hi : κ i = c then f i (x (E.symm ⟨i, hi⟩)) else 0

omit [NormedAddCommGroup A'] in
theorem placeExtendVector_of_eq (x : PiLp 2 fun _ : Fin (n + 1) => A') {i : Fin (h + 1)}
    (hi : κ i = c) : placeExtendVector E f x i = f i (x (E.symm ⟨i, hi⟩)) :=
  dite_eq_left hi

omit [NormedAddCommGroup A'] in
theorem placeExtendVector_of_ne (x : PiLp 2 fun _ : Fin (n + 1) => A') {i : Fin (h + 1)}
    (hi : κ i ≠ c) : placeExtendVector E f x i = 0 :=
  dite_eq_right hi

variable {f} (hf : ∀ i v, ‖f i v‖ = ‖v‖)

include hf in
theorem norm_placeExtendVector (x : PiLp 2 fun _ : Fin (n + 1) => A') :
    ‖placeExtendVector E f x‖ = ‖x‖ := by
  have h1 : ∑ i, ‖placeExtendVector E f x i‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i => κ i = c))
      fun i _ hi => by
        rw [placeExtendVector_of_ne E f x (by simpa using hi), norm_zero, zero_pow two_ne_zero],
      Finset.sum_subtype _ (p := fun i => κ i = c) (by simp)]
    refine (Equiv.sum_comp E _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [placeExtendVector_of_eq E f x (E j).2, hf, Subtype.coe_eta, Equiv.symm_apply_apply]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, h1]

/-- **The extension by zero**: the map of unit spheres which takes `x` to the vector with the
coordinates `f_i (x_i)` at the places `i` with `κ i = c`, and `0` at the others. -/
def placeExtend (x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) => A') 1) :
    sphere (0 : PiLp 2 fun _ : Fin (h + 1) => A) 1 :=
  ⟨placeExtendVector E f x.1, mem_sphere_zero_iff_norm.2
    ((norm_placeExtendVector E hf _).trans (mem_sphere_zero_iff_norm.1 x.2))⟩

theorem placeExtend_apply (x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) => A') 1) (j : Fin (n + 1)) :
    (placeExtend E hf x).1 (E j).1 = f (E j).1 (x.1 j) := by
  refine (placeExtendVector_of_eq E f x.1 (E j).2).trans ?_
  rw [Subtype.coe_eta, Equiv.symm_apply_apply]

theorem placeExtend_of_ne (x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) => A') 1) {i : Fin (h + 1)}
    (hi : κ i ≠ c) : (placeExtend E hf x).1 i = 0 :=
  placeExtendVector_of_ne E f x.1 hi

theorem continuous_placeExtend (hfc : ∀ i, Continuous (f i)) : Continuous (placeExtend E hf) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  by_cases hi : κ i = c
  · simp only [hi, dite_true]
    exact (hfc i).comp ((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val)
  · simp only [hi, dite_false]
    exact continuous_const

/-- A unit vector has a nonzero coordinate. -/
theorem exists_coordinate_ne_zero {m : ℕ} (x : sphere (0 : PiLp 2 fun _ : Fin m => A) 1) :
    ∃ i, x.1 i ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 : x.1 = 0 := PiLp.ext hc
  have h1 := mem_sphere_zero_iff_norm.1 x.2
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

include hf in
/-- **The image of the extension by zero** consists of the vectors `y` with `y_i = 0` for `κ i ≠ c`
and `y_i` in the image of `f_i` for all `i`. -/
theorem exists_placeExtend_eq (y : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => A) 1)
    (h0 : ∀ i, κ i ≠ c → y.1 i = 0) (hy : ∀ i, ∃ v, f i v = y.1 i) :
    ∃ x, placeExtend E hf x = y := by
  choose v hv using hy
  let x : PiLp 2 fun _ : Fin (n + 1) => A' := WithLp.toLp 2 fun j => v (E j).1
  have h1 : placeExtendVector E f x = y.1 := PiLp.ext fun i => by
    by_cases hi : κ i = c
    · rw [placeExtendVector_of_eq E f x hi, ← hv i]
      change f i (v (E (E.symm ⟨i, hi⟩)).1) = _
      rw [Equiv.apply_symm_apply]
    · rw [placeExtendVector_of_ne E f x hi, h0 i hi]
  refine ⟨⟨x, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext h1⟩
  rw [← norm_placeExtendVector E hf, h1]
  exact mem_sphere_zero_iff_norm.1 y.2

/-- The extensions by zero of `x` and `x'` are related by a map `φ` of the coordinates if and only
if `x` and `x'` are related by the corresponding map `ψ`. -/
theorem placeExtend_eq_iff {φ : A → A} {ψ : A' → A'} (h0 : φ 0 = 0)
    (hφ : ∀ i v, f i (ψ v) = φ (f i v)) (hi : ∀ i, Injective (f i))
    (x x' : sphere (0 : PiLp 2 fun _ : Fin (n + 1) => A') 1) :
    (∀ i, (placeExtend E hf x).1 i = φ ((placeExtend E hf x').1 i)) ↔
      ∀ j, x.1 j = ψ (x'.1 j) := by
  constructor
  · intro h1 j
    have h2 := h1 (E j).1
    rw [placeExtend_apply, placeExtend_apply, ← hφ] at h2
    exact hi _ h2
  · intro h1 i
    by_cases hc : κ i = c
    · obtain ⟨j, hj⟩ := E.surjective ⟨i, hc⟩
      obtain rfl : (E j).1 = i := congrArg Subtype.val hj
      rw [placeExtend_apply, placeExtend_apply, h1, hφ]
    · rw [placeExtend_of_ne E hf x hc, placeExtend_of_ne E hf x' hc, h0]

/-- **Disjoint unions of projective spaces**: let `π` be a map of the unit sphere of `Aʰ⁺¹` such
that the points of a fibre have the same zero coordinates, and let `ρ_n` be quotient maps of the
unit spheres of `A'ⁿ⁺¹` such that the extensions by zero of `x` and `x'` have the same image under
`π` if and only if `ρ_n x = ρ_n x'`. For a family `j` of different values of `κ` the extensions by
zero give an injective map of the disjoint union of the spaces `Q_{n_c - 1}`, where `n_c` is the
number of the places `i` with the value `κ i = c`. -/
theorem exists_pieces_map {P : Type*} [TopologicalSpace P] {Q : ℕ → Type*}
    [∀ n, TopologicalSpace (Q n)] {π : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => A) 1 → P}
    (hπ : Continuous π) (hπ0 : ∀ y y', π y = π y' → ∀ i, y.1 i ≠ 0 → y'.1 i ≠ 0)
    {ρ : ∀ n, sphere (0 : PiLp 2 fun _ : Fin (n + 1) => A') 1 → Q n}
    (hρ : ∀ n, IsQuotientMap (ρ n)) (hfc : ∀ i, Continuous (f i))
    (hπρ : ∀ (c : K) (n : ℕ) (E : Fin (n + 1) ≃ {i // κ i = c}) (x x'),
      π (placeExtend E hf x) = π (placeExtend E hf x') ↔ ρ n x = ρ n x')
    {J : Type*} {j : J → range κ} (hj : Injective j) :
    ∃ g : (Σ a, Q (Nat.card {i // κ i = (j a).1} - 1)) → P, Continuous g ∧ Injective g ∧
      range g = ⋃ a, range fun x => π (placeExtend (placesEquiv κ (j a)) hf x) := by
  refine exists_sigma_map (fun a => hρ _) (fun a => hπ.comp (continuous_placeExtend _ hf hfc))
    (fun a => hπρ _ _ _) fun a b x x' hx => hj (Subtype.ext ?_)
  obtain ⟨i, hi⟩ := exists_coordinate_ne_zero x
  have h1 : (placeExtend (placesEquiv κ (j a)) hf x).1 (placesEquiv κ (j a) i).1 ≠ 0 := by
    rw [placeExtend_apply]
    exact fun h0 => hi (norm_eq_zero.1 (by rw [← hf, h0, norm_zero]))
  by_contra hne
  exact hπ0 _ _ hx _ h1 (placeExtend_of_ne _ hf _ fun h2 =>
    hne ((placesEquiv κ (j a) i).2.symm.trans h2))

/-- The points `π y` of the union of the images, if the coordinates are not changed: the nonzero
coordinates of `y` belong to one value of `κ`. -/
theorem mem_iUnion_pieces_iff {P : Type*} {π : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => A) 1 → P}
    (hπ0 : ∀ y y', π y = π y' → ∀ i, y.1 i ≠ 0 → y'.1 i ≠ 0) {J : Type*} (j : J → range κ)
    {f : Fin (h + 1) → A → A} (hf : ∀ i v, ‖f i v‖ = ‖v‖) (hid : ∀ i v, f i v = v)
    (y : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => A) 1) :
    (π y ∈ ⋃ a, range fun x => π (placeExtend (placesEquiv κ (j a)) hf x)) ↔
      ∃ a, ∀ i, κ i ≠ (j a).1 → y.1 i = 0 := by
  rw [mem_iUnion]
  refine exists_congr fun a => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx⟩ i hi
    by_contra h0
    exact hπ0 _ _ hx.symm i h0 (placeExtend_of_ne _ hf x hi)
  · obtain ⟨x, hx⟩ := exists_placeExtend_eq (placesEquiv κ (j a)) hf y hy fun i => ⟨_, hid i _⟩
    exact ⟨x, congrArg π hx⟩

end Coordinates

section Map

variable {A : Type*} [NormedAddCommGroup A] {h : ℕ}

/-- **Maps by coordinates**: the map of the unit sphere of `Aʰ⁺¹` which takes `x` to the vector with
the coordinates `f_i (x_i)`, for norm-preserving `f_i`. -/
def coordMap (f : Fin (h + 1) → A → A) (hf : ∀ i v, ‖f i v‖ = ‖v‖)
    (x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => A) 1) :
    sphere (0 : PiLp 2 fun _ : Fin (h + 1) => A) 1 :=
  ⟨WithLp.toLp 2 fun i => f i (x.1 i), mem_sphere_zero_iff_norm.2 (by
    refine Eq.trans ?_ (mem_sphere_zero_iff_norm.1 x.2)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => by rw [PiLp.toLp_apply, hf])⟩

theorem coordMap_apply (f : Fin (h + 1) → A → A) (hf : ∀ i v, ‖f i v‖ = ‖v‖)
    (x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => A) 1) (i : Fin (h + 1)) :
    (coordMap f hf x).1 i = f i (x.1 i) :=
  rfl

theorem continuous_coordMap {T : Type*} [TopologicalSpace T] {f : T → Fin (h + 1) → A → A}
    (hf : ∀ t i v, ‖f t i v‖ = ‖v‖) (hc : ∀ i, Continuous fun p : T × A => f p.1 i p.2) :
    Continuous fun p : T × sphere (0 : PiLp 2 fun _ : Fin (h + 1) => A) 1 =>
      coordMap (f p.1) (hf p.1) p.2 :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (hc i).comp (continuous_fst.prodMk ((PiLp.continuous_apply 2 _ i).comp
      (continuous_subtype_val.comp continuous_snd))))) _

end Map

end TopComb
