module

public import TopComb.MetricThickening.Complex

@[expose] public section

/-!
# Vietoris complexes of open covers

For a cover `𝒰` of a space `X`, the Vietoris complex of `𝒰` has the points of `X` as vertices, and a
nonempty finite set of points is a face if it is contained in a member of `𝒰`
(`TopComb.vietorisComplex`). If the members of the cover are open, every face `σ` lies in an open
set all of whose nonempty finite subsets are faces. This property of a simplicial complex is
`TopComb.HasOpenFaces`; a complex has it exactly if it is the Vietoris complex of an open cover
(`hasOpenFaces_iff_exists_vietorisComplex`). There is no condition on the diameters of the members.

Vietoris–Rips complexes `VR(X; r)` and Čech complexes with strict inequalities have open faces
(`hasOpenFaces_vietorisRipsLtComplex`, `hasOpenFaces_cechLtComplex`), and so have the Čech complexes
of a subspace `X` of a metric space `Z` with centers in `Z` (`TopComb.ambientCechComplex`).

Source: new; see `new-results/metric-thickenings`.
-/

open Set Metric

namespace TopComb

variable {X : Type*}

/-- Every face of the complex `K` lies in an open set all of whose nonempty finite subsets are faces
of `K`. -/
def HasOpenFaces [TopologicalSpace X] (K : AbstractSimplicialComplex X) : Prop :=
  ∀ σ ∈ K, ∃ U : Set X, IsOpen U ∧ (σ : Set X) ⊆ U ∧
    ∀ τ : Finset X, τ.Nonempty → (τ : Set X) ⊆ U → τ ∈ K

/-- The Vietoris complex of a cover `𝒰` of `X`: a nonempty finite set of points is a face if it is
contained in a member of `𝒰`. -/
def vietorisComplex (𝒰 : Set (Set X)) (h𝒰 : ⋃₀ 𝒰 = univ) : AbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∃ U ∈ 𝒰, (σ : Set X) ⊆ U}
  isRelLowerSet_faces := fun _ ⟨hσ, U, hU, hσU⟩ =>
    ⟨hσ, fun _ hτσ hτ => ⟨hτ, U, hU, (Finset.coe_subset.2 hτσ).trans hσU⟩⟩
  singleton_mem x := by
    obtain ⟨U, hU, hx⟩ := mem_sUnion.1 (h𝒰.symm ▸ mem_univ x)
    exact ⟨Finset.singleton_nonempty x, U, hU, by simpa using hx⟩

theorem mem_vietorisComplex {𝒰 : Set (Set X)} {h𝒰 : ⋃₀ 𝒰 = univ} {σ : Finset X} :
    σ ∈ vietorisComplex 𝒰 h𝒰 ↔ σ.Nonempty ∧ ∃ U ∈ 𝒰, (σ : Set X) ⊆ U := Iff.rfl

/-- The Vietoris complex of an open cover has open faces. -/
theorem hasOpenFaces_vietorisComplex [TopologicalSpace X] {𝒰 : Set (Set X)} (h𝒰 : ⋃₀ 𝒰 = univ)
    (hopen : ∀ U ∈ 𝒰, IsOpen U) : HasOpenFaces (vietorisComplex 𝒰 h𝒰) := by
  rintro σ ⟨-, U, hU, hσU⟩
  exact ⟨U, hopen U hU, hσU, fun τ hτ hτU => ⟨hτ, U, hU, hτU⟩⟩

/-- A complex has open faces exactly if it is the Vietoris complex of an open cover. -/
theorem hasOpenFaces_iff_exists_vietorisComplex [TopologicalSpace X]
    {K : AbstractSimplicialComplex X} :
    HasOpenFaces K ↔ ∃ (𝒰 : Set (Set X)) (h𝒰 : ⋃₀ 𝒰 = univ), (∀ U ∈ 𝒰, IsOpen U) ∧
      K = vietorisComplex 𝒰 h𝒰 := by
  constructor
  · intro hK
    refine ⟨{U | IsOpen U ∧ ∀ τ : Finset X, τ.Nonempty → (τ : Set X) ⊆ U → τ ∈ K}, ?_,
      fun U hU => hU.1, SetLike.ext fun σ => ⟨fun hσ => ?_, ?_⟩⟩
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨U, hU, hx, h⟩ := hK {x} (K.singleton_mem x)
      exact ⟨U, ⟨hU, h⟩, by simpa using hx⟩
    · obtain ⟨U, hU, hσU, h⟩ := hK σ hσ
      exact ⟨(K.isRelLowerSet_faces hσ).1, U, ⟨hU, h⟩, hσU⟩
    · rintro ⟨hσ, U, hU, hσU⟩
      exact hU.2 σ hσ hσU
  · rintro ⟨𝒰, h𝒰, hopen, rfl⟩
    exact hasOpenFaces_vietorisComplex h𝒰 hopen

section MetricSpace

variable [MetricSpace X]

/-- The Vietoris–Rips complex of the sets of diameter less than `r` has open faces: a face of
diameter `t < r` lies in the union of the balls of radius `(r - t) / 3` around its points. -/
theorem hasOpenFaces_vietorisRipsLtComplex {r : ℝ} (hr : 0 < r) :
    HasOpenFaces (vietorisRipsLtComplex X hr) := by
  intro σ hσ
  obtain ⟨hne, hd⟩ : σ ∈ vietorisRipsLt X r := hσ
  set t := (σ ×ˢ σ).sup' (hne.product hne) fun p => dist p.1 p.2 with htdef
  have ht : t < r := (Finset.sup'_lt_iff _).2 fun p hp =>
    hd _ (Finset.mem_product.1 hp).1 _ (Finset.mem_product.1 hp).2
  refine ⟨⋃ x ∈ σ, ball x ((r - t) / 3), isOpen_biUnion fun _ _ => isOpen_ball,
    fun x hx => mem_iUnion₂.2 ⟨x, hx, mem_ball_self (by linarith)⟩, fun τ hτ hτU => ⟨hτ, ?_⟩⟩
  intro a ha b hb
  obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 (hτU ha)
  obtain ⟨y, hy, hby⟩ := mem_iUnion₂.1 (hτU hb)
  have hxy : dist x y ≤ t :=
    Finset.le_sup' (fun p : X × X => dist p.1 p.2) (Finset.mk_mem_product hx hy)
  linarith [mem_ball.1 hax, mem_ball.1 hby, dist_triangle4 a x y b, dist_comm y b]

/-- The Čech complex of the open balls of radius `r` with centers in `X` has open faces. -/
theorem hasOpenFaces_cechLtComplex {r : ℝ} (hr : 0 < r) : HasOpenFaces (cechLtComplex X hr) := by
  intro σ hσ
  obtain ⟨-, c, hc⟩ : σ ∈ cechLt X r := hσ
  exact ⟨ball c r, isOpen_ball, fun x hx => mem_ball_comm.1 (hc x hx),
    fun τ hτ hτU => ⟨hτ, c, fun x hx => mem_ball_comm.1 (hτU hx)⟩⟩

end MetricSpace

variable {Z : Type*} [MetricSpace Z]

/-- The Čech complex of `X` with centers in `Z`, for a map `e : X → Z`, for example the inclusion of
a subspace: a nonempty finite set of points of `X` is a face if its image lies in an open ball of
radius `r` around a point of `Z`. -/
def ambientCechComplex (e : X → Z) {r : ℝ} (hr : 0 < r) : AbstractSimplicialComplex X :=
  vietorisComplex (range fun z : Z => e ⁻¹' ball z r) <| eq_univ_of_forall fun x =>
    ⟨e ⁻¹' ball (e x) r, mem_range_self _, mem_ball_self hr⟩

theorem mem_ambientCechComplex {e : X → Z} {r : ℝ} {hr : 0 < r} {σ : Finset X} :
    σ ∈ ambientCechComplex e hr ↔ σ.Nonempty ∧ ∃ z : Z, ∀ x ∈ σ, dist (e x) z < r := by
  rw [ambientCechComplex, mem_vietorisComplex, exists_range_iff]
  rfl

/-- The Čech complex of `X` with centers in `Z` has open faces if the map `X → Z` is continuous. -/
theorem hasOpenFaces_ambientCechComplex [TopologicalSpace X] {e : X → Z} (he : Continuous e)
    {r : ℝ} (hr : 0 < r) : HasOpenFaces (ambientCechComplex e hr) :=
  hasOpenFaces_vietorisComplex _ <| by
    rintro _ ⟨z, rfl⟩
    exact isOpen_ball.preimage he

end TopComb
