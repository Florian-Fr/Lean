module

public import TopComb.ConfigurationCoincidences.CosetIndex

/-!
# Coincidences on the orbits of an elementary abelian group

Let `G` be a finite elementary abelian `p`-group with `p ^ k` elements, `k ≥ 1`, and let `X` be a
path connected `G`-space such that the representations of `G` on `H^i(X; 𝔽_p)` are filtered induced
for `1 ≤ i ≤ (d - 1) (p ^ k - p ^ (k - 1))`; for example `H^i(X; 𝔽_p) = 0` in these degrees. Then
for every continuous map `f : X → ℝᵈ` there are a point `x` and an element `g ≠ 1` of `G` with
`f x = f (g x)` (`exists_coincidence`). This is the first coincidence theorem in Section 8.4 of
P. V. M. Blagojević, W. Lück and G. M. Ziegler, *Equivariant topology of configuration spaces*,
J. Topology 8 (2015), 414–456. It continues results of F. R. Cohen and J. E. Connett, *A
coincidence theorem related to the Borsuk–Ulam theorem*, Proc. Amer. Math. Soc. 44 (1974), and of
F. R. Cohen and L. Lusk, *Coincidence point results for spaces with free ℤ_p-actions*, Proc. Amer.
Math. Soc. 49 (1975).

The element `g` can be found in any given subgroup `H ≠ 1` (`exists_coincidence_mem`), with
`|G| - |G/H|` in place of `p ^ k - p ^ (k - 1)`.

* The space `X` has to be connected: every injective map from the discrete space `G` to `ℝᵈ` is a
  map without such a coincidence, and `H^i(G; 𝔽_p) = 0` for all `i > 0`.
* The action does not have to be free, and `X` does not have to be a Hausdorff space.
* For `d ≤ 1` the condition on the cohomology is empty.

Proof: without a coincidence on the orbits of `H` the map `x ↦ (a ↦ f (a⁻¹ x))` is a `G`-map from
`X` to the space of the families `G → ℝᵈ` that are injective on the left cosets of `H`. Its partial
Fadell–Husseini index on the page `(d - 1) (|G| - |G/H|) + 2` is not zero, whereas that of `X` is
zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb.ConfigurationCohomology TopComb.JoinBorel

namespace TopComb.ConfigurationCoincidences

variable {p k d : ℕ} [Fact p.Prime] {G : Type} {V : Type} {X : Type} [TopologicalSpace X]

/-- The `G`-map `x ↦ (a ↦ f (a⁻¹ x))` from `X` to the space of the families `G → V` that are
injective on the left cosets of `H`, for a map `f : X → V` with `f (h x) ≠ f x` for all `x` and all
elements `h ≠ 1` of `H`. -/
def orbitMap [Group G] [MulAction G X] [ContinuousConstSMul G X] [TopologicalSpace V]
    (H : Subgroup G) (f : C(X, V)) (hf : ∀ x, ∀ h ∈ H, f x = f (h • x) → h = 1) :
    EquivariantMap G X (cosetConfiguration V H) where
  toFun x := ⟨fun a ↦ f (a⁻¹ • x), mem_cosetConfiguration.2 fun a h hh he ↦ by
    refine hf ((a * h)⁻¹ • x) h hh (he.trans (congrArg f ?_))
    rw [mul_inv_rev, ← mul_smul, mul_inv_cancel_left]⟩
  continuous_toFun :=
    (continuous_pi fun a ↦ f.continuous.comp (continuous_const_smul a⁻¹)).subtype_mk _
  map_smul' g x := Subtype.ext (funext fun a ↦ congrArg f (by
    rw [mul_inv_rev, inv_inv, mul_smul]))

/-- A continuous real function on a connected `G`-space takes the same value at `x` and `h x` for
some `x`, if `h` has finite order. -/
theorem exists_eq_smul_of_real [Group G] [MulAction G X] [ContinuousConstSMul G X]
    [PreconnectedSpace X] [Nonempty X] {h : G} (hh : IsOfFinOrder h) {f : X → ℝ}
    (hf : Continuous f) : ∃ x, f x = f (h • x) := by
  let u (x : X) : ℝ := f (h • x) - f x
  have hu : Continuous u := (hf.comp (continuous_const_smul h)).sub hf
  have hsum (x : X) : ∑ i ∈ Finset.range (orderOf h), u (h ^ i • x) = 0 := by
    have h₁ := Finset.sum_range_sub (fun i ↦ f (h ^ i • x)) (orderOf h)
    rw [pow_orderOf_eq_one, pow_zero, sub_self] at h₁
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h₁
    change f (h • h ^ i • x) - _ = _
    rw [← mul_smul, ← pow_succ']
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hne : (Finset.range (orderOf h)).Nonempty :=
    Finset.nonempty_range_iff.2 hh.orderOf_pos.ne'
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hne ((hsum x₀).trans
    (Finset.sum_const_zero (s := Finset.range (orderOf h))).symm).le
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le hne
    ((Finset.sum_const_zero (s := Finset.range (orderOf h))).trans (hsum x₀).symm).le
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hu ⟨_, hi⟩ ⟨_, hj⟩
  exact ⟨x, (sub_eq_zero.1 hx).symm⟩

variable [CommGroup G] [Finite G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [PathConnectedSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **Coincidences on the orbits of a subgroup.** Let `G` be a finite elementary abelian `p`-group,
`H ≠ 1` a subgroup and `V` a real vector space of dimension `d`. Let `X` be a path connected
`G`-space such that the representations of `G` on `H^i(X; 𝔽_p)` are filtered induced for
`1 ≤ i ≤ (d - 1) (|G| - |G/H|)`. Then for every continuous map `f : X → V` there are `x ∈ X` and
`g ∈ H`, `g ≠ 1`, with `f x = f (g x)`. -/
theorem exists_coincidence_mem (hexp : ∀ g : G, g ^ p = 1) {H : Subgroup G} (hH : H ≠ ⊥)
    (hV : Module.finrank ℝ V = d)
    (hX : ∀ i, 1 ≤ i → i ≤ (d - 1) * (Nat.card G - H.index) →
      IsFilteredInduced (cohomologyRepresentation G (ZMod p) X i))
    {f : X → V} (hf : Continuous f) : ∃ x : X, ∃ g ∈ H, g ≠ 1 ∧ f x = f (g • x) := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · obtain ⟨⟨h, hh⟩, hh'⟩ := H.ne_bot_iff_exists_ne_one.1 hH
    have hh' : h ≠ 1 := fun h' ↦ hh' (Subtype.ext h')
    obtain ⟨l, hl⟩ : ∃ l : V →L[ℝ] ℝ, Function.Injective l := by
      obtain ⟨l, hl⟩ := (finrank_le_iff_exists_linearMap (R := ℝ) (M := V) (M' := ℝ)).1
        (by rw [Module.finrank_self]; omega)
      exact ⟨LinearMap.toContinuousLinearMap l, hl⟩
    obtain ⟨x, hx⟩ := exists_eq_smul_of_real (isOfFinOrder_of_finite h) (l.continuous.comp hf)
    exact ⟨x, h, hh, hh', hl hx⟩
  · by_contra! hcon
    exact (isEmpty_equivariantMap_cosetConfiguration hexp hH hd hV hX).false
      (orbitMap H ⟨f, hf⟩ fun x h hh he ↦ by_contra fun hne ↦ hcon x h hh hne he)

/-- **The first coincidence theorem** (P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant
topology of configuration spaces*, J. Topology 8 (2015), Section 8.4). Let `G` be an elementary
abelian group with `p ^ k` elements, `k ≥ 1`, and let `V` be a real vector space of dimension `d`.
Let `X` be a path connected `G`-space such that the representations of `G` on `H^i(X; 𝔽_p)` are
filtered induced for `1 ≤ i ≤ (d - 1) (p ^ k - p ^ (k - 1))`. Then for every continuous map
`f : X → V` there are `x ∈ X` and `g ∈ G`, `g ≠ 1`, with `f x = f (g x)`. -/
theorem exists_coincidence (hexp : ∀ g : G, g ^ p = 1) (hG : Nat.card G = p ^ k) (hk : 0 < k)
    (hV : Module.finrank ℝ V = d)
    (hX : ∀ i, 1 ≤ i → i ≤ (d - 1) * (p ^ k - p ^ (k - 1)) →
      IsFilteredInduced (cohomologyRepresentation G (ZMod p) X i))
    {f : X → V} (hf : Continuous f) : ∃ x : X, ∃ g : G, g ≠ 1 ∧ f x = f (g • x) := by
  obtain ⟨H, hH, hH'⟩ := exists_subgroup_index_eq hG hk
  rw [← hH', ← hG] at hX
  obtain ⟨x, g, -, hg⟩ := exists_coincidence_mem hexp hH hV hX hf
  exact ⟨x, g, hg⟩

/-- **Coincidences for acyclic spaces.** Let `X` be a path connected `G`-space with
`H^i(X; 𝔽_p) = 0` for `1 ≤ i ≤ (d - 1) (p ^ k - p ^ (k - 1))`, for an elementary abelian group `G`
with `p ^ k` elements, `k ≥ 1`. Then for every continuous map `f` from `X` to a real vector space of
dimension `d` there are `x ∈ X` and `g ∈ G`, `g ≠ 1`, with `f x = f (g x)`. -/
theorem exists_coincidence_of_subsingleton (hexp : ∀ g : G, g ^ p = 1) (hG : Nat.card G = p ^ k)
    (hk : 0 < k) (hV : Module.finrank ℝ V = d)
    (hX : ∀ i, 1 ≤ i → i ≤ (d - 1) * (p ^ k - p ^ (k - 1)) →
      Subsingleton (CohomologyGroup (ZMod p) (TopCat.of X) i))
    {f : X → V} (hf : Continuous f) : ∃ x : X, ∃ g : G, g ≠ 1 ∧ f x = f (g • x) :=
  exists_coincidence hexp hG hk hV (fun i hi hi' ↦
    have := hX i hi hi'
    isFilteredInduced_of_subsingleton) hf

end TopComb.ConfigurationCoincidences
