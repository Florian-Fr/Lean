module

public import TopComb.PseudosphereArrangements.Covectors
public import TopComb.PseudosphereArrangements.SignedIsomorphisms
public import TopComb.PseudosphereArrangements.BallPairs
public import TopComb.OrientedMatroid.TopeGraph
import TopComb.OrientedMatroid.SphereArrangement

/-!
# Arrangements of pseudospheres

This file contains the definition of arrangements of pseudospheres in a space `X`, usually a sphere,
as families of subsets, and the oriented matroid of an arrangement.

## Main definitions

* `IsSidedPseudosphere C S P N`: there is a homeomorphism of a standard sphere with `C` that carries
  the equator to `S` and the two closed hemispheres to `P` and `N`. So `S` is a pseudosphere in `C`
  with the closed sides `P` and `N`. The pseudospheres considered here are always tame in this
  sense.
* `PseudosphereArrangement I X`: distinct pseudospheres `S i` in `X` with closed sides `side i 1`
  and `side i (-1)`, such that every nonempty intersection `S_A` of some of the `S i` is a sphere,
  and for every nonempty `S_A` and every `i` either `S_A ⊆ S i`, or `S_A ∩ S i` is a pseudosphere in
  `S_A` with the closed sides `S_A ∩ side i 1` and `S_A ∩ side i (-1)`.
* `PseudosphereArrangement.IsEssential`: the intersection of all `S i` is empty.
* `PseudosphereArrangement.sign`: the sign vector of a point.
* `PseudosphereArrangement.toOrientedMatroid`, `PseudosphereArrangement.toInvolution`: the oriented
  matroid of an arrangement, given by covectors on `I` and in the form `(I × ℤˣ, *, 𝒞)`; the
  elements `(i, 1)` and `(i, -1)` are the two sides of `S i`.

## Main results

* `PseudosphereArrangement.mem_circuits_iff`: the circuits are the minimal sets `A` of sides with
  `A ∩ A* = ∅` that cover the sphere.
* `PseudosphereArrangement.rank_toInvolution`: the oriented matroid of an essential arrangement in
  the sphere of dimension `n` has rank `n + 1`.
* `PseudosphereArrangement.ofSign`: arrangements from sign functions.

## References

* J. Folkman, J. Lawrence, *Oriented matroids*, J. Combin. Theory Ser. B 25 (1978), 199–236.
* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

open SignVector

variable {X I : Type*} [TopologicalSpace X]

/-- The subset `S` of `C` is a pseudosphere in `C` with the closed sides `P` and `N`: there is a
homeomorphism of a standard sphere with `C` that carries the equator to `S`, the upper closed
hemisphere to `P` and the lower closed hemisphere to `N`. -/
def IsSidedPseudosphere (C S P N : Set X) : Prop :=
  ∃ (j : ℕ) (f : UnitSphere j ≃ₜ C), S = (fun x => (f x : X)) '' {x | x.1 (Fin.last j) = 0} ∧
    P = (fun x => (f x : X)) '' {x | 0 ≤ x.1 (Fin.last j)} ∧
    N = (fun x => (f x : X)) '' {x | x.1 (Fin.last j) ≤ 0}

/-- An arrangement of pseudospheres in the space `X`, with the index set `I`. -/
structure PseudosphereArrangement (I X : Type*) [TopologicalSpace X] where
  /-- The pseudospheres. -/
  pseudosphere : I → Set X
  /-- The closed sides of the pseudospheres. -/
  side : I → ℤˣ → Set X
  /-- Every member is a pseudosphere, and the two sets `side i u` are its closed sides. -/
  isSided : ∀ i, IsSidedPseudosphere univ (pseudosphere i) (side i 1) (side i (-1))
  /-- The pseudospheres are distinct. -/
  injective : Function.Injective pseudosphere
  /-- Every nonempty intersection of pseudospheres is a sphere. -/
  inter_sphere : ∀ A : Set I, (⋂ i ∈ A, pseudosphere i).Nonempty →
    ∃ j, IsTopSphere j (⋂ i ∈ A, pseudosphere i)
  /-- For every nonempty intersection `S_A` and every `i` either `S_A ⊆ S i`, or `S_A ∩ S i` is a
  pseudosphere in `S_A` with the closed sides `S_A ∩ side i u`. -/
  inter_sided : ∀ (A : Set I) (i : I), (⋂ i ∈ A, pseudosphere i).Nonempty →
    (⋂ i ∈ A, pseudosphere i) ⊆ pseudosphere i ∨
      IsSidedPseudosphere (⋂ i ∈ A, pseudosphere i) ((⋂ i ∈ A, pseudosphere i) ∩ pseudosphere i)
        ((⋂ i ∈ A, pseudosphere i) ∩ side i 1) ((⋂ i ∈ A, pseudosphere i) ∩ side i (-1))

/-! ### Sides and signs -/

/-- Pseudospheres with sides in terms of a sign function. -/
theorem isSidedPseudosphere_iff {C : Set X} {g : X → SignType} :
    IsSidedPseudosphere C {x ∈ C | g x = 0} {x ∈ C | g x = 0 ∨ g x = 1}
      {x ∈ C | g x = 0 ∨ g x = -1} ↔ ∃ j, IsCut j C g := by
  refine exists_congr fun j => exists_congr fun f => ?_
  have hi : Function.Injective fun x => (f x : X) := fun x y h => f.injective (Subtype.ext h)
  constructor
  · rintro ⟨h1, h2, h3⟩ x
    have k1 : g (f x) = 0 ↔ x.1 (Fin.last j) = 0 := by
      have := Set.ext_iff.1 h1 (f x)
      rw [hi.mem_set_image] at this
      exact ⟨fun h => this.1 ⟨(f x).2, h⟩, fun h => (this.2 h).2⟩
    have k2 : (g (f x) = 0 ∨ g (f x) = 1) ↔ 0 ≤ x.1 (Fin.last j) := by
      have := Set.ext_iff.1 h2 (f x)
      rw [hi.mem_set_image] at this
      exact ⟨fun h => this.1 ⟨(f x).2, h⟩, fun h => (this.2 h).2⟩
    rcases lt_trichotomy (x.1 (Fin.last j)) 0 with h | h | h
    · rw [sign_neg h]
      exact aux _ (fun h' => h.not_ge (k2.1 (Or.inl h'))) fun h' => h.not_ge (k2.1 (Or.inr h'))
    · rw [h, sign_zero, k1, h]
    · rw [sign_pos h]
      exact (k2.2 h.le).resolve_left fun h' => h.ne' (k1.1 h')
  · intro h
    have key : ∀ (P : SignType → Prop) (Q : ℝ → Prop), (∀ t, P (SignType.sign t) ↔ Q t) →
        {x ∈ C | P (g x)} = (fun x => (f x : X)) '' {x | Q (x.1 (Fin.last j))} := by
      intro P Q hPQ
      ext y
      constructor
      · rintro ⟨hy, hyP⟩
        refine ⟨f.symm ⟨y, hy⟩, ?_, by simp⟩
        rw [mem_ofPred_eq, ← hPQ, ← h, f.apply_symm_apply]
        exact hyP
      · rintro ⟨x, hx, rfl⟩
        refine ⟨(f x).2, ?_⟩
        change P (g (f x))
        rw [h, hPQ]
        exact hx
    refine ⟨key (· = 0) (· = 0) fun t => sign_eq_zero_iff,
      key (fun s => s = 0 ∨ s = 1) (0 ≤ ·) fun t => ?_,
      key (fun s => s = 0 ∨ s = -1) (· ≤ 0) fun t => ?_⟩
    · rw [sign_eq_zero_iff, sign_eq_one_iff, le_iff_eq_or_lt, eq_comm]
    · rw [sign_eq_zero_iff, sign_eq_neg_one_iff, le_iff_eq_or_lt]
where
  aux : ∀ a : SignType, a ≠ 0 → a ≠ 1 → a = -1 := by decide

theorem IsSidedPseudosphere.exists_sign {C S P N : Set X} (h : IsSidedPseudosphere C S P N) :
    ∃ g : X → SignType, S = {x ∈ C | g x = 0} ∧ P = {x ∈ C | g x = 0 ∨ g x = 1} ∧
      N = {x ∈ C | g x = 0 ∨ g x = -1} := by
  classical
  obtain ⟨j, f, h1, h2, h3⟩ := h
  let g : X → SignType := fun x =>
    if hx : x ∈ C then SignType.sign ((f.symm ⟨x, hx⟩).1 (Fin.last j)) else 0
  have hg : ∀ x, g (f x) = SignType.sign (x.1 (Fin.last j)) := fun x => by simp [g]
  obtain ⟨k1, k2, k3⟩ : S = _ ∧ P = _ ∧ N = _ := ⟨h1, h2, h3⟩
  have key : ∀ (p : SignType → Prop) (Q : ℝ → Prop), (∀ t, p (SignType.sign t) ↔ Q t) →
      (fun x => (f x : X)) '' {x | Q (x.1 (Fin.last j))} = {x ∈ C | p (g x)} := by
    intro p Q hPQ
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(f x).2, ?_⟩
      change p (g (f x))
      rw [hg, hPQ]
      exact hx
    · rintro ⟨hy, hyP⟩
      refine ⟨f.symm ⟨y, hy⟩, ?_, by simp⟩
      rw [mem_ofPred_eq, ← hPQ, ← hg, f.apply_symm_apply]
      exact hyP
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [k1]
    exact key (· = 0) (· = 0) fun t => sign_eq_zero_iff
  · rw [k2]
    exact key (fun s => s = 0 ∨ s = 1) (0 ≤ ·) fun t => by
      rw [sign_eq_zero_iff, sign_eq_one_iff, le_iff_eq_or_lt, eq_comm]
  · rw [k3]
    exact key (fun s => s = 0 ∨ s = -1) (· ≤ 0) fun t => by
      rw [sign_eq_zero_iff, sign_eq_neg_one_iff, le_iff_eq_or_lt]

namespace PseudosphereArrangement

variable (𝒜 : PseudosphereArrangement I X) {x : X} {i : I} {A : Set I}

/-- The arrangement is essential if the intersection of all pseudospheres is empty. -/
def IsEssential : Prop := ⋂ i, 𝒜.pseudosphere i = ∅

open Classical in
/-- The sign vector of a point: the sign at `i` is zero on the pseudosphere, and otherwise it is the
sign of the side that contains the point. -/
noncomputable def sign (x : X) (i : I) : SignType :=
  if x ∈ 𝒜.pseudosphere i then 0 else if x ∈ 𝒜.side i 1 then 1 else -1

private theorem sign_aux₁ : ∀ a : SignType, a ≠ 0 → a ≠ 1 → a = -1 := by decide

private theorem sign_aux₂ : (1 : SignType) ≠ -1 := by decide

theorem sign_eq_of {g : X → SignType} (h1 : 𝒜.pseudosphere i = {x ∈ univ | g x = 0})
    (h2 : 𝒜.side i 1 = {x ∈ univ | g x = 0 ∨ g x = 1}) (x : X) : 𝒜.sign x i = g x := by
  have k1 : x ∈ 𝒜.pseudosphere i ↔ g x = 0 := by
    rw [h1]; exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  have k2 : x ∈ 𝒜.side i 1 ↔ g x = 0 ∨ g x = 1 := by
    rw [h2]; exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  unfold sign
  split_ifs with h h'
  · exact (k1.1 h).symm
  · exact ((k2.1 h').resolve_left fun h0 => h (k1.2 h0)).symm
  · exact (sign_aux₁ _ (fun h0 => h (k1.2 h0)) fun h0 => h' (k2.2 (Or.inr h0))).symm

@[simp]
theorem sign_eq_zero : 𝒜.sign x i = 0 ↔ x ∈ 𝒜.pseudosphere i := by
  unfold sign
  split_ifs with h h' <;> simp [h]

/-- A point lies on a closed side if and only if its sign is zero or the sign of this side. -/
theorem mem_side {u : ℤˣ} :
    x ∈ 𝒜.side i u ↔ 𝒜.sign x i = 0 ∨ 𝒜.sign x i = SignType.sign (u : ℤ) := by
  obtain ⟨g, h1, h2, h3⟩ := (𝒜.isSided i).exists_sign
  rw [𝒜.sign_eq_of h1 h2]
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [h2]
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  · rw [h3]
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem flat_sign (A : Set I) : flat univ 𝒜.sign A = ⋂ i ∈ A, 𝒜.pseudosphere i := by
  ext x
  simp [mem_flat]

/-- The signs of an arrangement of pseudospheres satisfy the conditions of `IsArrangement`. -/
theorem isArrangement : IsArrangement univ 𝒜.sign where
  sphere A hA := by
    rw [flat_sign] at hA ⊢
    exact 𝒜.inter_sphere A hA
  cut A i hA := by
    rw [flat_sign] at hA ⊢
    refine (𝒜.inter_sided A i hA).imp (fun h x hx => 𝒜.sign_eq_zero.2 (h hx)) fun h => ?_
    rw [← isSidedPseudosphere_iff]
    convert h using 1
    · ext x
      exact and_congr_right fun _ => 𝒜.sign_eq_zero
    · ext x
      exact and_congr_right fun _ => (𝒜.mem_side (u := 1)).symm
    · ext x
      exact and_congr_right fun _ => (𝒜.mem_side (u := -1)).symm

/-- An arrangement of pseudospheres from a sign function. -/
def ofSign (σ : X → I → SignType) (h : IsArrangement univ σ) (h0 : ∀ i, ∃ x, σ x i ≠ 0)
    (hinj : Function.Injective fun i => {x | σ x i = 0}) : PseudosphereArrangement I X where
  pseudosphere i := {x | σ x i = 0}
  side i u := {x | σ x i = 0 ∨ σ x i = SignType.sign (u : ℤ)}
  isSided i := by
    obtain ⟨x, hx⟩ := h0 i
    have h1 := (h.cut ∅ i ⟨x, by simp⟩).resolve_left fun h1 => hx (h1 x (by simp))
    rw [flat_empty, ← isSidedPseudosphere_iff] at h1
    simpa using h1
  injective := hinj
  inter_sphere A hA := by
    have h1 : flat univ σ A = ⋂ i ∈ A, {x | σ x i = 0} := by
      ext x
      simp [mem_flat]
    rw [← h1] at hA ⊢
    exact h.sphere A hA
  inter_sided A i hA := by
    have h1 : flat univ σ A = ⋂ i ∈ A, {x | σ x i = 0} := by
      ext x
      simp [mem_flat]
    rw [← h1] at hA ⊢
    exact (h.cut A i hA).imp (fun h x hx => h x hx) fun h => isSidedPseudosphere_iff.2 h

@[simp]
theorem sign_ofSign (σ : X → I → SignType) (h : IsArrangement univ σ) (h0 : ∀ i, ∃ x, σ x i ≠ 0)
    (hinj : Function.Injective fun i => {x | σ x i = 0}) : (ofSign σ h h0 hinj).sign = σ := by
  funext x i
  refine sign_eq_of _ (g := fun x => σ x i) ?_ ?_ x
  · ext x
    simp [ofSign]
  · ext x
    simp [ofSign]

theorem exists_sign_ne_zero (i : I) : ∃ x, 𝒜.sign x i ≠ 0 := by
  obtain ⟨g, h1, h2, h3⟩ := (𝒜.isSided i).exists_sign
  have h := 𝒜.isSided i
  rw [h1, h2, h3, isSidedPseudosphere_iff] at h
  obtain ⟨j, hj⟩ := h
  obtain ⟨x, -, hx⟩ := hj.exists_eq (s := 1) (by decide)
  exact ⟨x, by rw [𝒜.sign_eq_of h1 h2, hx]; decide⟩

/-! ### The oriented matroid -/

end PseudosphereArrangement

private theorem cover_aux : ∀ a s : SignType, s ≠ 0 → (¬(a = 0 ∨ a = s) ↔ a = -s) := by decide

private theorem unit_ne_zero : ∀ u : ℤˣ, SignType.sign (u : ℤ) ≠ 0 := by decide

private theorem unit_exists : ∀ a : SignType, a ≠ 0 → ∃ u : ℤˣ, a = SignType.sign (u : ℤ) := by
  decide

/-- The closed sides of `Y` cover `Z` if and only if there is a circuit that conforms to `Y`. -/
theorem IsArrangement.subset_iUnion_iff [Finite I] {Z : Set X} {σ : X → I → SignType}
    (h : IsArrangement Z σ) (hZ : Z.Nonempty) (Y : I → SignType) :
    (Z ⊆ ⋃ p ∈ InvolutionOrientedMatroid.graphSet Y,
      {x | σ x p.1 = 0 ∨ σ x p.1 = SignType.sign (p.2 : ℤ)}) ↔
    ∃ C ∈ h.toOrientedMatroid.circuits, C ≤ₛ Y := by
  have key : ∀ x, (∀ p ∈ InvolutionOrientedMatroid.graphSet Y,
      ¬(σ x p.1 = 0 ∨ σ x p.1 = SignType.sign (p.2 : ℤ))) ↔ ∀ i, Y i ≠ 0 → σ x i = -Y i := by
    intro x
    constructor
    · intro h1 i hi
      obtain ⟨u, hu⟩ := unit_exists _ hi
      have h2 := h1 (i, u) hu
      rw [hu]
      exact (cover_aux _ _ (unit_ne_zero u)).1 h2
    · rintro h1 ⟨i, u⟩ (hu : Y i = _)
      refine (cover_aux _ _ (unit_ne_zero u)).2 ?_
      rw [← hu]
      exact h1 i (hu ▸ unit_ne_zero u)
  constructor
  · intro hU
    refine (h.toOrientedMatroid.exists_circuit_or_covector Y).resolve_right ?_
    rintro ⟨W, hW, hWY⟩
    -- a point with the signs `-Y`
    obtain ⟨x, hx, hxY⟩ : ∃ x ∈ Z, ∀ i, Y i ≠ 0 → σ x i = -Y i := by
      rcases hW with rfl | ⟨x, hx, rfl⟩
      · obtain ⟨x, hx⟩ := hZ
        exact ⟨x, hx, fun i hi => absurd (SignType.neg_eq_zero_iff.1 (hWY i hi).symm) hi⟩
      · exact ⟨x, hx, hWY⟩
    obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.1 (hU hx)
    exact (key x).2 hxY p hp hpx
  · rintro ⟨C, hC, hCY⟩ x hx
    by_contra h1
    have h2 : ∀ i, Y i ≠ 0 → σ x i = -Y i := (key x).1 fun p hp hpx =>
      h1 (mem_iUnion₂.2 ⟨p, hp, hpx⟩)
    exact OrientedMatroid.not_covector_of_circuit hC hCY (h.apply_mem_covectors hx) h2

private theorem graphSet_mono {Y W : I → SignType} (h : Y ≤ₛ W) :
    InvolutionOrientedMatroid.graphSet Y ⊆ InvolutionOrientedMatroid.graphSet W := by
  rintro ⟨i, u⟩ (hu : Y i = _)
  exact (h i (hu ▸ unit_ne_zero u)).symm.trans hu

private theorem exists_graphSet_eq [Finite I] (M : OrientedMatroid I) {A : Set (I × ℤˣ)}
    (h : A ∩ (InvolutionOrientedMatroid.ofOrientedMatroid M).star '' A = ∅) :
    ∃ Y, InvolutionOrientedMatroid.graphSet Y = A := by
  classical
  have h1 : ∀ i u, (i, u) ∈ A → (i, -u) ∉ A := fun i u h2 h3 =>
    h.subset ⟨h2, (i, -u), h3, Prod.ext rfl (neg_neg u)⟩
  refine ⟨fun i => if (i, 1) ∈ A then 1 else if (i, -1) ∈ A then -1 else 0, ?_⟩
  ext ⟨i, u⟩
  change (if (i, 1) ∈ A then 1 else if (i, -1) ∈ A then -1 else 0 : SignType) = _ ↔ _
  have h2 := h1 i 1
  rcases Int.units_eq_one_or u with rfl | rfl
  · by_cases h3 : (i, (1 : ℤˣ)) ∈ A <;> by_cases h4 : (i, (-1 : ℤˣ)) ∈ A <;> simp [h3, h4]
  · by_cases h3 : (i, (1 : ℤˣ)) ∈ A <;> by_cases h4 : (i, (-1 : ℤˣ)) ∈ A <;>
      simp_all

/-- **Circuits are minimal covers.** Let `Z` be nonempty. The circuits of the oriented matroid on
`I × ℤˣ` are the minimal sets `A` with `A ∩ A* = ∅` whose closed sides cover `Z`. -/
theorem IsArrangement.mem_circuits_iff [Finite I] {Z : Set X} {σ : X → I → SignType}
    (h : IsArrangement Z σ) (hZ : Z.Nonempty) (C : Set (I × ℤˣ)) :
    C ∈ (InvolutionOrientedMatroid.ofOrientedMatroid h.toOrientedMatroid).circuits ↔
      Minimal (fun A => A ∩ (InvolutionOrientedMatroid.ofOrientedMatroid
        h.toOrientedMatroid).star '' A = ∅ ∧
          Z ⊆ ⋃ p ∈ A, {x | σ x p.1 = 0 ∨ σ x p.1 = SignType.sign (p.2 : ℤ)}) C := by
  set O := InvolutionOrientedMatroid.ofOrientedMatroid h.toOrientedMatroid
  constructor
  · rintro hC
    refine ⟨⟨O.inter_star C hC, ?_⟩, ?_⟩
    · obtain ⟨Y, hY, rfl⟩ := hC
      exact (h.subset_iUnion_iff hZ Y).2 ⟨Y, hY, Conforms.refl Y⟩
    · rintro A ⟨h1, h2⟩ hAC
      obtain ⟨Y, rfl⟩ := exists_graphSet_eq _ h1
      obtain ⟨D, hD, hDY⟩ := (h.subset_iUnion_iff hZ Y).1 h2
      have h3 := graphSet_mono hDY
      have h4 : InvolutionOrientedMatroid.graphSet D = C := by
        by_contra hne
        exact O.clutter _ ⟨D, hD, rfl⟩ _ hC hne (h3.trans hAC)
      exact h4 ▸ h3
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨Y, rfl⟩ := exists_graphSet_eq _ h1
    obtain ⟨D, hD, hDY⟩ := (h.subset_iUnion_iff hZ Y).1 h2
    have h4 : InvolutionOrientedMatroid.graphSet D ∈ O.circuits := ⟨D, hD, rfl⟩
    have h5 := h3 ⟨O.inter_star _ h4, (h.subset_iUnion_iff hZ D).2 ⟨D, hD, Conforms.refl D⟩⟩
      (graphSet_mono hDY)
    rwa [(graphSet_mono hDY).antisymm h5] at h4

namespace PseudosphereArrangement

variable [Finite I] (𝒜 : PseudosphereArrangement I X)

/-- The oriented matroid of an arrangement of pseudospheres: the covectors are the sign vectors of
the points and the zero vector. -/
noncomputable def toOrientedMatroid : OrientedMatroid I := 𝒜.isArrangement.toOrientedMatroid

theorem mem_covectors {W : I → SignType} :
    W ∈ 𝒜.toOrientedMatroid.covectors ↔ W = 0 ∨ ∃ x, 𝒜.sign x = W := by
  simp [toOrientedMatroid, 𝒜.isArrangement.mem_covectors_toOrientedMatroid]

/-- **The oriented matroid of an arrangement of pseudospheres** in the form `(I × ℤˣ, *, 𝒞)`. The
element `(i, u)` is the closed side `side i u`, and `*` exchanges the two sides of a pseudosphere.
-/
noncomputable def toInvolution : InvolutionOrientedMatroid (I × ℤˣ) :=
  .ofOrientedMatroid 𝒜.toOrientedMatroid

@[simp]
theorem star_toInvolution (p : I × ℤˣ) : 𝒜.toInvolution.star p = (p.1, -p.2) := rfl

/-- **The circuits of the oriented matroid of an arrangement** are the minimal sets `A` of closed
sides with `A ∩ A* = ∅` that cover the space. -/
theorem mem_circuits_iff [Nonempty X] (C : Set (I × ℤˣ)) : C ∈ 𝒜.toInvolution.circuits ↔
    Minimal (fun A => A ∩ 𝒜.toInvolution.star '' A = ∅ ∧ ⋃ p ∈ A, 𝒜.side p.1 p.2 = univ) C := by
  have h := 𝒜.isArrangement.mem_circuits_iff univ_nonempty C
  have h1 : ∀ (i : I) (u : ℤˣ),
      {x | 𝒜.sign x i = 0 ∨ 𝒜.sign x i = SignType.sign (u : ℤ)} = 𝒜.side i u :=
    fun i u => Set.ext fun x => 𝒜.mem_side.symm
  simp only [h1, univ_subset_iff] at h
  exact h

omit [Finite I] in
theorem flat_univ_eq_empty_iff : flat univ 𝒜.sign univ = ∅ ↔ 𝒜.IsEssential := by
  rw [flat_sign, biInter_univ, IsEssential]

/-- **The rank** of the oriented matroid of an essential arrangement in the sphere of dimension `n`
is `n + 1`. -/
theorem rank_toOrientedMatroid {n : ℕ} (𝒜 : PseudosphereArrangement I (UnitSphere n))
    (h : 𝒜.IsEssential) : 𝒜.toOrientedMatroid.rank = n + 1 :=
  𝒜.isArrangement.rank_eq ⟨(Homeomorph.Set.univ _).symm⟩ (𝒜.flat_univ_eq_empty_iff.2 h)

theorem rank_toInvolution {n : ℕ} (𝒜 : PseudosphereArrangement I (UnitSphere n))
    (h : 𝒜.IsEssential) : 𝒜.toInvolution.rank = n + 1 :=
  (InvolutionOrientedMatroid.rank_ofOrientedMatroid _).trans (𝒜.rank_toOrientedMatroid h)

/-- The converse: an arrangement whose oriented matroid has the full rank is essential. -/
theorem isEssential_of_rank {n : ℕ} (𝒜 : PseudosphereArrangement I (UnitSphere n))
    (h : 𝒜.toOrientedMatroid.rank = n + 1) : 𝒜.IsEssential := by
  rw [← flat_univ_eq_empty_iff]
  rcases 𝒜.isArrangement.flat_eq_empty_or ⟨(Homeomorph.Set.univ _).symm⟩ univ with h1 | ⟨j, -, h1⟩
  · exact h1.1
  · rw [OrientedMatroid.rk_univ] at h1
    change 𝒜.toOrientedMatroid.rank + j = n at h1
    omega

/-- The oriented matroid of an arrangement is simple. -/
theorem isSimple_toOrientedMatroid : 𝒜.toOrientedMatroid.IsSimple := by
  intro i j hij
  by_contra! hcon
  have h0 : ∀ x, 𝒜.sign x i = 0 → 𝒜.sign x j = 0 := fun x hx =>
    hcon _ (𝒜.mem_covectors.2 (Or.inr ⟨x, rfl⟩)) hx
  -- then the pseudosphere of `i` is contained in the one of `j`, and both are equal
  refine hij (𝒜.injective ?_)
  have h1 : i ∈ 𝒜.toOrientedMatroid.toMatroid.closure {j} := by
    have h2 : j ∈ 𝒜.toOrientedMatroid.toMatroid.closure {i} :=
      OrientedMatroid.mem_closure_toMatroid.2 fun W hW h => hcon W hW (h i rfl)
    have h3 : j ∉ 𝒜.toOrientedMatroid.toMatroid.closure ∅ := fun h => by
      obtain ⟨x, hx⟩ := 𝒜.exists_sign_ne_zero j
      exact hx (OrientedMatroid.mem_closure_toMatroid.1 h _
        (𝒜.mem_covectors.2 (Or.inr ⟨x, rfl⟩)) (by simp))
    have h4 := 𝒜.toOrientedMatroid.toMatroid.closure_exchange (X := ∅) (e := j) (f := i)
      ⟨by simpa using h2, h3⟩
    simpa using h4.1
  ext x
  rw [← sign_eq_zero, ← sign_eq_zero]
  refine ⟨h0 x, fun hx => ?_⟩
  exact OrientedMatroid.mem_closure_toMatroid.1 h1 _ (𝒜.mem_covectors.2 (Or.inr ⟨x, rfl⟩))
    fun f hf => by rw [mem_singleton_iff.1 hf, hx]

end PseudosphereArrangement

end TopComb.PseudosphereArrangements
