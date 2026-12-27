module

public import TopComb.TopObstruction.Cancel
public import TopComb.TopObstruction.Necessity

@[expose] public section

/-!
# Equivariant maps without zeros and the primary obstruction

Let a finite group `G` act on a finite free simplicial complex `K` with faces of at most
`dim V + 1` vertices, and linearly on a real vector space `V` of dimension at least two. For
equivariant vertex values `y` that are generic, an equivariant map `|K| → V ∖ 0` exists if and only
if the orientation cochain `obsTerm b K y` is the coboundary of an equivariant alternating
cochain (`exists_equivariant_ne_zero_iff`). Generic values exist by `exists_generic` if no face
contains two vertices of one orbit. This is the primary obstruction in the top dimension in the
language of mapping degrees; compare T. tom Dieck, *Transformation Groups*, II.3.

* `obsTerm_eq_obs`: `obsTerm b K y` is the obstruction cochain of `linMap y`;
* `exists_isEqv_cobdry_eq_obsTerm`: the necessity for the simplexwise linear map, without a
  condition on the dimensions.
-/

noncomputable section

open Finset

namespace TopComb.TopObstruction

variable {G U : Type*} [Group G] [MulAction G U] [Fintype U] {m : ℕ}

section Linear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq U]
  [FiniteDimensional ℝ V] (b : Module.Basis (Fin (m + 1)) ℝ V)

/-- On the ordered top faces the orientation cochain is the obstruction cochain of the simplexwise
linear map. -/
theorem obsTerm_eq_obs {K : Set (Finset U)} {y : U → V}
    (haff : ∀ c ∈ K, ∀ x : Fin (m + 2) → U, Function.Injective x → (∀ i, x i ∈ c) →
      hdet b (fun i => y (x i)) ≠ 0) {x : Fin (m + 2) → U} (hx : FaceTuple K x) :
    obsTerm b K y x = obs b (linMap y) x := by
  classical
  rw [obsTerm, ite_eq_left hx]
  obtain ⟨hinj, c, hc, hxc⟩ := hx
  rw [obs_linMap b y x (haff c hc x hinj hxc)]

/-- **Necessity for generic vertex values.** If there is an equivariant map `|K| → V ∖ 0` on a finite
free complex `K`, the orientation cochain of generic equivariant vertex values is the coboundary
of an equivariant alternating cochain. -/
theorem exists_isEqv_cobdry_eq_obsTerm [Finite G] (ρ : G →* (V ≃L[ℝ] V)) {K : Set (Finset U)}
    (hK : AKS.FreeCx G K) {y : U → V} (hy : ∀ (g : G) u, y (g • u) = ρ g (y u))
    (hlin : ∀ c ∈ K, ∀ (k : ℕ) (x : Fin k → U), k ≤ m + 1 → Function.Injective x →
      (∀ i, x i ∈ c) → LinearIndependent ℝ fun i => y (x i))
    (haff : ∀ c ∈ K, ∀ x : Fin (m + 2) → U, Function.Injective x → (∀ i, x i ∈ c) →
      hdet b (fun i => y (x i)) ≠ 0)
    {g : (U → ℝ) → V} (hg : ContinuousOn g (Realization K))
    (hge : ∀ h : G, ∀ q ∈ Realization K, g (AKS.pAct h q) = ρ h (g q))
    (hg0 : ∀ q ∈ Realization K, g q ≠ 0) :
    ∃ e : (Fin (m + 1) → U) → ℤ, IsEqv ⊤ (chiDet ρ) e ∧ IsAlt e ∧
      ∀ x : Fin (m + 2) → U, FaceTuple K x → cobdry e x = obsTerm b K y x := by
  obtain ⟨e, he, hea, hec⟩ := exists_isEqv_cobdry_eq_obs_of_freeCx b hK ρ
    (continuous_linMap y).continuousOn hg (fun h q _ => linMap_pAct ρ hy h q) hge
    (fun q hq hcard => linMap_ne_zero hq.2.1 fun w hw hws => hlin _ hq.2.2 _ w hcard hw hws) hg0
  exact ⟨e, he, hea, fun x hx => (hec x hx).trans (obsTerm_eq_obs b haff hx).symm⟩

end Linear

/-- **The primary obstruction in the top dimension.** A finite group `G` acts on a finite free
complex `K` with faces of at most `m + 2` vertices and linearly on `V`, `dim V = m + 1 ≥ 2`. For
generic equivariant vertex values `y`, there is an equivariant map `|K| → V ∖ 0` if and only if the
orientation cochain of `y` is the coboundary of an equivariant alternating cochain. -/
theorem exists_equivariant_ne_zero_iff [Finite G] [DecidableEq U] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin (m + 1)) ℝ V) (hm : 1 ≤ m) (ρ : G →* (V ≃L[ℝ] V)) {K : Set (Finset U)}
    (hK : AKS.FreeCx G K) (hdim : ∀ c ∈ K, c.card ≤ m + 2) {y : U → V}
    (hy : ∀ (g : G) u, y (g • u) = ρ g (y u))
    (hlin : ∀ c ∈ K, ∀ (k : ℕ) (x : Fin k → U), k ≤ m + 1 → Function.Injective x →
      (∀ i, x i ∈ c) → LinearIndependent ℝ fun i => y (x i))
    (haff : ∀ c ∈ K, ∀ x : Fin (m + 2) → U, Function.Injective x → (∀ i, x i ∈ c) →
      hdet b (fun i => y (x i)) ≠ 0) :
    (∃ f : (U → ℝ) → V, ContinuousOn f (Realization K) ∧ (∀ p ∈ Realization K, f p ≠ 0) ∧
      ∀ (g : G), ∀ p ∈ Realization K, f (AKS.pAct g p) = ρ g (f p)) ↔
    ∃ e : (Fin (m + 1) → U) → ℤ, IsEqv ⊤ (chiDet ρ) e ∧ IsAlt e ∧
      ∀ x : Fin (m + 2) → U, FaceTuple K x → cobdry e x = obsTerm b K y x := by
  cases nonempty_fintype G
  constructor
  · rintro ⟨f, hf, hf0, hfe⟩
    exact exists_isEqv_cobdry_eq_obsTerm b ρ hK hy hlin haff hf hfe hf0
  · rintro ⟨e, he, hea, hce⟩
    obtain ⟨Φ, hΦc, hΦ0, hΦe, hobs⟩ :=
      exists_map_obs_eq_zero b hm ρ hK hy hlin haff he hea hce
    exact exists_equivariant_extension (b' := b) hm hK hdim ρ hΦc.continuousOn hΦ0
      (fun g p _ => hΦe g p)
      fun c hc x hx hxc => hobs x ⟨hx, c, hc, fun i => (hxc (x i)).2 ⟨i, rfl⟩⟩

end TopComb.TopObstruction
