module

public import MetricReconstruction.OpenRipsWeakEquivalence
public import TauCeti.Topology.CWComplex.Classical.CWType
import Mathlib.Analysis.SpecificLimits.Basic
import TopComb.Nerve.HomotopyNerveMap
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic

@[expose] public section

/-!
# Open metric thickenings of separable spaces

A countable cover of finite faces by open face sets gives a good cover of the
metric thickening. The mass deficits are chosen with total at most one, so that
every nonempty finite intersection can be contracted by trimming onto the
common open set. The nerve is a CW model. Whitehead's theorem upgrades the
barycentric weak equivalence to a homotopy equivalence. For an open partition into
separable pieces containing the faces, the mass deficit bound can be imposed separately
in each piece. A sequence of arbitrarily fine star-finite covers also permits a mass
deficit bound, by reducing finite intersections to subfamilies chosen from the finite
membership patterns at each level.
-/

noncomputable section

open AbstractSimplicialComplex Metric Set TopComb TauCeti TauCeti.SetLike TopologicalSpace
open scoped Classical ContinuousMap Topology

namespace MetricReconstruction

universe u

variable {X : Type u} [MetricSpace X]

/-- The weak realization of an abstract simplicial complex has CW type. -/
theorem cwType_realization {Y : Type u} (K : AbstractSimplicialComplex Y) :
    CWType K.Realization := by
  let : LinearOrder Y := IsWellOrder.linearOrder WellOrderingRel
  let := realizationCWComplex K
  infer_instance

private def massDeficit (n : ℕ) : ℝ := ((1 : ℝ) / 2) ^ n / 2

private theorem massThreshold_mem_Ico (n : ℕ) : 1 - massDeficit n ∈ Ico 0 1 := by
  have hn : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  dsimp [massDeficit]
  exact ⟨by linarith, sub_lt_self _ (by positivity)⟩

private theorem sum_massDeficit_le_one_of_injOn {ι : Type u} (e : ι → ℕ) (τ : Finset ι)
    (he : Set.InjOn e (↑τ : Set ι)) : (∑ i ∈ τ, massDeficit (e i)) ≤ 1 := by
  have hsum : Summable massDeficit := summable_geometric_two.div_const 2
  have htotal : ∑' n, massDeficit n = 1 := by
    simp only [massDeficit, tsum_div_const, tsum_geometric_two]
    norm_num
  have h := hsum.sum_le_tsum (τ.image e) (by intro i hi; dsimp [massDeficit]; positivity)
  rw [Finset.sum_image (fun _ hi _ hj h => he hi hj h), htotal] at h
  exact h

private theorem countable_thresholds (ι : Type u) [Countable ι] :
    ∃ ℓ : ι → ℝ, (∀ i, ℓ i < 1) ∧
      ∀ τ : Finset ι, ∑ i ∈ τ, (1 - ℓ i) ≤ 1 := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  exact ⟨fun i => 1 - massDeficit (e i), fun i => (massThreshold_mem_Ico _).2, fun τ => by
    simp only [sub_sub_cancel]
    exact sum_massDeficit_le_one_of_injOn e τ he.injOn⟩

/-- An open good cover gives a CW model for a metric thickening. -/
theorem cwType_thickening_of_goodCover {K : AbstractSimplicialComplex X} {ι : Type u}
    (V : ι → Set (ComplexThickening K)) (hVo : ∀ i, IsOpen (V i))
    (hVne : ∀ i, (V i).Nonempty) (hVcov : ⋃ i, V i = univ)
    (hVgood : ∀ τ : Finset ι, τ.Nonempty → (⋂ i ∈ τ, V i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ τ, V i)) :
    CWType (ComplexThickening K) := by
  obtain ⟨eX, -⟩ := Nerve.exists_homotopyEquiv_projSpace V hVo hVne hVcov
  obtain ⟨eN, -⟩ := Nerve.exists_homotopyEquiv_projRealization V hVne hVgood
  let := cwType_realization (nerve V hVne)
  exact (eX.symm.trans eN).cwType

/-- With a countable family of open face sets containing all faces of bounded diameter,
the metric thickening has the homotopy type of a CW complex. -/
theorem cwType_thickening_of_countable_open_face_cover
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    {ι : Type u} [Countable ι] (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty)
    (hface : ∀ i (τ : Finset X), τ.Nonempty → (↑τ : Set X) ⊆ U i → τ ∈ K)
    (hcover : ∀ σ : Finset X, σ ∈ K → ∃ i, (↑σ : Set X) ⊆ U i) :
    CWType (ComplexThickening K) := by
  obtain ⟨ℓ, hlt, hbudget⟩ := countable_thresholds ι
  obtain ⟨V, hVo, hVne, hVcov, hVgood⟩ :=
    exists_goodCover_thickening_of_open_face_cover K hD hdiam U hopen hne hface hcover
      ℓ hlt hbudget
  exact cwType_thickening_of_goodCover V hVo hVne hVcov hVgood

private theorem exists_countable_open_face_family
    (K : AbstractSimplicialComplex X) (P : Set X) (hP : IsOpen P)
    (hsep : SeparableSpace P)
    (hopen : ∀ σ : Finset X, σ ∈ K → ∃ U : Set X, IsOpen U ∧ (↑σ : Set X) ⊆ U ∧
      ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U → τ ∈ K) :
    ∃ (ι : Type u) (_ : Countable ι) (U : ι → Set X),
      (∀ i, IsOpen (U i)) ∧ (∀ i, (U i).Nonempty) ∧ (∀ i, U i ⊆ P) ∧
        (∀ i (τ : Finset X), τ.Nonempty → (↑τ : Set X) ⊆ U i → τ ∈ K) ∧
          ∀ σ : Finset X, σ ∈ K → (↑σ : Set X) ⊆ P →
            ∃ i, (↑σ : Set X) ⊆ U i := by
  let : SeparableSpace P := hsep
  let : SecondCountableTopology P := UniformSpace.secondCountable_of_separable P
  let B := TopologicalSpace.countableBasis P
  let U (A : Finset B) : Set X := ⋃ b ∈ A, Subtype.val '' (b : Set P)
  let ι := {A : Finset B // (U A).Nonempty ∧
    ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U A → τ ∈ K}
  refine ⟨ι, inferInstance, fun i => U i.1, (fun i => ?_), (fun i => i.2.1),
    (fun i x hx => ?_), (fun i => i.2.2), ?_⟩
  · exact isOpen_iUnion fun b => isOpen_iUnion fun _ =>
      hP.isOpenEmbedding_subtypeVal.isOpenMap _ (TopologicalSpace.isOpen_of_mem_countableBasis b.2)
  · obtain ⟨b, hb, y, hy, rfl⟩ := mem_iUnion₂.mp hx
    exact y.2
  · intro σ hσ hσP
    obtain ⟨O, hO, hσO, hfaces⟩ := hopen σ hσ
    have hbasic (x : σ) : ∃ b : B,
        (x : X) ∈ Subtype.val '' (b : Set P) ∧ Subtype.val '' (b : Set P) ⊆ O := by
      let y : P := ⟨x, hσP x.2⟩
      obtain ⟨b, hb, hyb, hbO⟩ :=
        (TopologicalSpace.isBasis_countableBasis P).exists_subset_of_mem_open
          (show y ∈ Subtype.val ⁻¹' O from hσO x.2) (hO.preimage continuous_subtype_val)
      exact ⟨⟨b, hb⟩, ⟨y, hyb, rfl⟩, image_subset_iff.mpr hbO⟩
    choose b hb hbO using hbasic
    let A := σ.attach.image b
    have hσA : (↑σ : Set X) ⊆ U A := fun x hx =>
      mem_iUnion₂.mpr
        ⟨b ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, by simp, rfl⟩, hb _⟩
    have hAO : U A ⊆ O := by
      intro x hx
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hv
      exact hbO y hxv
    have hne := (K.isRelLowerSet_faces hσ).1.to_set.mono hσA
    exact ⟨⟨A, hne, fun τ hτ hτA => hfaces τ hτ (hτA.trans hAO)⟩, hσA⟩

/-- In a separable metric space, every open face cover of a complex with uniformly bounded
face diameters gives a CW model for the metric thickening. -/
theorem cwType_thickening_of_separable_open_face_cover [SeparableSpace X]
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    (hopen : ∀ σ : Finset X, σ ∈ K → ∃ U : Set X, IsOpen U ∧ (↑σ : Set X) ⊆ U ∧
      ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U → τ ∈ K) :
    CWType (ComplexThickening K) := by
  let : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  obtain ⟨ι, hι, U, ho, hn, -, hf, hcov⟩ :=
    exists_countable_open_face_family K univ isOpen_univ inferInstance hopen
  let : Countable ι := hι
  exact cwType_thickening_of_countable_open_face_cover K hD hdiam U ho hn hf
    (fun σ hσ => hcov σ hσ (subset_univ _))

/-- If each face lies in one piece of an open partition into separable subspaces, the
thickening has CW type. The partition may have uncountably many pieces. -/
theorem cwType_thickening_of_open_separable_partition
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    (hopen : ∀ σ : Finset X, σ ∈ K → ∃ U : Set X, IsOpen U ∧ (↑σ : Set X) ⊆ U ∧
      ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U → τ ∈ K)
    {J : Type u} (q : X → J) (hqo : ∀ j, IsOpen {x | q x = j})
    (hqs : ∀ j, SeparableSpace {x | q x = j})
    (hsplit : ∀ σ : Finset X, σ ∈ K → ∃ j, ∀ x ∈ σ, q x = j) :
    CWType (ComplexThickening K) := by
  choose I hI U hUo hUne hUP hface hcover using fun j =>
    exists_countable_open_face_family K {x | q x = j} (hqo j) (hqs j) hopen
  choose n hn using fun j => @exists_injective_nat (I j) (hI j)
  let ι := Σ j, I j
  let V (i : ι) := U i.1 i.2
  let e (i : ι) := n i.1 i.2
  let ℓ (i : ι) := 1 - massDeficit (e i)
  have hbudget (τ : Finset ι) (σ : Finset X) (hσ : σ ∈ K)
      (hmeet : ∀ i ∈ τ, (↑σ ∩ V i).Nonempty) : ∑ i ∈ τ, (1 - ℓ i) ≤ 1 := by
    obtain ⟨j, hj⟩ := hsplit σ hσ
    have hg (i) (hi : i ∈ τ) : i.1 = j := by
      obtain ⟨x, hx, hxi⟩ := hmeet i hi
      exact (hUP i.1 i.2 hxi).symm.trans (hj x hx)
    have hinj : Set.InjOn e (↑τ : Set ι) := by
      rintro ⟨i, a⟩ ha ⟨k, b⟩ hb hab
      have hik : i = k := (hg _ ha).trans (hg _ hb).symm
      subst k
      exact congrArg (Sigma.mk i) (hn i hab)
    simpa only [ℓ, sub_sub_cancel] using sum_massDeficit_le_one_of_injOn e τ hinj
  have hcov (σ : Finset X) (hσ : σ ∈ K) : ∃ i, (↑σ : Set X) ⊆ V i := by
    obtain ⟨j, hj⟩ := hsplit σ hσ
    obtain ⟨i, hi⟩ := hcover j σ hσ hj
    exact ⟨⟨j, i⟩, hi⟩
  obtain ⟨W, hWo, hWne, hWcov, hWgood⟩ :=
    exists_goodCover_thickening_of_jointly_met_open_faces K hD hdiam V
      (fun i => hUo i.1 i.2) (fun i => hUne i.1 i.2) (fun i => hface i.1 i.2) hcov ℓ
      (fun i => massThreshold_mem_Ico (e i)) hbudget
  exact cwType_thickening_of_goodCover W hWo hWne hWcov hWgood

/-- The barycentric map is a homotopy equivalence when faces admit open enlargements
and lie in individual pieces of an open partition into separable subspaces. -/
theorem toThickening_homotopyEquiv_of_open_separable_partition
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    (hopen : ∀ σ : Finset X, σ ∈ K → ∃ U : Set X, IsOpen U ∧ (↑σ : Set X) ⊆ U ∧
      ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U → τ ∈ K)
    {J : Type u} (q : X → J) (hqo : ∀ j, IsOpen {x | q x = j})
    (hqs : ∀ j, SeparableSpace {x | q x = j})
    (hsplit : ∀ σ : Finset X, σ ∈ K → ∃ j, ∀ x ∈ σ, q x = j) :
    ∃ e : K.Realization ≃ₕ ComplexThickening K,
      e.toFun = ComplexThickening.toThickening K := by
  let := cwType_realization K
  let := cwType_thickening_of_open_separable_partition K hD hdiam hopen q hqo hqs hsplit
  have h := toThickening_isWeakHomotopyEquivalence_of_open_face_cover K hD hdiam hopen
  exact ⟨h.homotopyEquiv, h.homotopyEquiv_toFun⟩

/-- For a separable metric space, the barycentric map from the weak realization is a
homotopy equivalence when every face has an open enlargement whose finite subsets are faces. -/
theorem toThickening_homotopyEquiv_of_separable_open_face_cover [SeparableSpace X]
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    (hopen : ∀ σ : Finset X, σ ∈ K → ∃ U : Set X, IsOpen U ∧ (↑σ : Set X) ⊆ U ∧
      ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U → τ ∈ K) :
    ∃ e : K.Realization ≃ₕ ComplexThickening K,
      e.toFun = ComplexThickening.toThickening K := by
  let := cwType_realization K
  let := cwType_thickening_of_separable_open_face_cover K hD hdiam hopen
  have h := toThickening_isWeakHomotopyEquivalence_of_open_face_cover K hD hdiam hopen
  exact ⟨h.homotopyEquiv, h.homotopyEquiv_toFun⟩

/-- Every finite face of the open Rips complex has an open enlargement at the same scale. -/
theorem open_face_cover_vietorisRipsLt {r : ℝ} (hr : 0 < r) :
    ∀ A : Finset X, A ∈ vietorisRipsLtComplex X hr → ∃ U : Set X, IsOpen U ∧
      (↑A : Set X) ⊆ U ∧
        ∀ B : Finset X, B.Nonempty → (↑B : Set X) ⊆ U →
          B ∈ vietorisRipsLtComplex X hr := by
  intro A hA
  have hA : A ∈ vietorisRipsLt X r := hA
  let t := (A ×ˢ A).sup' (hA.1.product hA.1) (fun p => dist p.1 p.2)
  have ht : t < r := (Finset.sup'_lt_iff _).2 fun p hp =>
    hA.2 _ (Finset.mem_product.mp hp).1 _ (Finset.mem_product.mp hp).2
  let ε := (r - t) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  let U : Set X := ⋃ x ∈ A, ball x ε
  refine ⟨U, isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball,
    fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_ball_self hε⟩, fun B hB hBU => ?_⟩
  change B ∈ vietorisRipsLt X r
  refine ⟨hB, fun a ha b hb => ?_⟩
  obtain ⟨x, hx, hax⟩ := mem_iUnion₂.mp (hBU ha)
  obtain ⟨y, hy, hby⟩ := mem_iUnion₂.mp (hBU hb)
  have hxy : dist x y ≤ t :=
    Finset.le_sup' (s := A ×ˢ A) (b := (x, y)) (fun p : X × X => dist p.1 p.2)
      (Finset.mem_product.mpr ⟨hx, hy⟩)
  have heq : ε = (r - t) / 3 := rfl
  linarith [mem_ball.mp hax, mem_ball.mp hby, dist_triangle4 a x y b, dist_comm y b]

/-- At every positive open Rips scale on a separable metric space, the barycentric map
is a homotopy equivalence. -/
theorem toThickening_openRips_homotopyEquiv_of_separable [SeparableSpace X] {r : ℝ}
    (hr : 0 < r) :
    ∃ e : (vietorisRipsLtComplex X hr).Realization ≃ₕ
      ComplexThickening (vietorisRipsLtComplex X hr),
      e.toFun = ComplexThickening.toThickening (vietorisRipsLtComplex X hr) := by
  exact toThickening_homotopyEquiv_of_separable_open_face_cover _ hr.le
    (fun _ hσ => dist_le_of_mem_vietorisRipsLt hσ) (open_face_cover_vietorisRipsLt hr)

/-- Every finite face of the open Čech complex has an open enlargement at the same scale. -/
theorem open_face_cover_cechLt {r : ℝ} (hr : 0 < r) :
    ∀ A : Finset X, A ∈ cechLtComplex X hr → ∃ U : Set X, IsOpen U ∧
      (↑A : Set X) ⊆ U ∧
        ∀ B : Finset X, B.Nonempty → (↑B : Set X) ⊆ U → B ∈ cechLtComplex X hr := by
  intro A hA
  obtain ⟨_, c, hc⟩ := mem_cechLt.mp (show A ∈ cechLt X r from hA)
  refine ⟨ball c r, isOpen_ball, fun x hx => ?_, fun B hB hBU => ?_⟩
  · simpa only [mem_ball, dist_comm c x] using hc x hx
  · exact mem_cechLt.mpr ⟨hB, c, fun x hx => by
      simpa only [mem_ball, dist_comm x c] using hBU hx⟩

/-- At every positive open Čech scale on a separable metric space, the barycentric map
is a homotopy equivalence. -/
theorem toThickening_openCech_homotopyEquiv_of_separable [SeparableSpace X] {r : ℝ}
    (hr : 0 < r) :
    ∃ e : (cechLtComplex X hr).Realization ≃ₕ ComplexThickening (cechLtComplex X hr),
      e.toFun = ComplexThickening.toThickening (cechLtComplex X hr) := by
  exact toThickening_homotopyEquiv_of_separable_open_face_cover _ (show 0 ≤ 2 * r by positivity)
    (fun _ hσ => dist_le_of_mem_cechLt hσ) (open_face_cover_cechLt hr)

private theorem isOpen_fiber_of_eq_of_dist_lt {J : Type u} (q : X → J) {r : ℝ} (hr : 0 < r)
    (hstep : ∀ x y, dist x y < r → q x = q y) (j : J) : IsOpen {x | q x = j} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact Filter.mem_of_superset (Metric.ball_mem_nhds x hr)
    (fun y hy => (hstep y x (mem_ball.mp hy)).trans hx)

/-- At an open Rips scale, separability of a partition constant along Rips edges suffices
for the barycentric map to be a homotopy equivalence. -/
theorem toThickening_openRips_homotopyEquiv_of_open_separable_partition {r : ℝ}
    (hr : 0 < r) {J : Type u} (q : X → J) (hstep : ∀ x y, dist x y < r → q x = q y)
    (hqs : ∀ j, SeparableSpace {x | q x = j}) :
    ∃ e : (vietorisRipsLtComplex X hr).Realization ≃ₕ
      ComplexThickening (vietorisRipsLtComplex X hr),
      e.toFun = ComplexThickening.toThickening (vietorisRipsLtComplex X hr) := by
  refine toThickening_homotopyEquiv_of_open_separable_partition _ hr.le
    (fun _ hσ => dist_le_of_mem_vietorisRipsLt hσ) (open_face_cover_vietorisRipsLt hr)
    q (isOpen_fiber_of_eq_of_dist_lt q hr hstep) hqs ?_
  intro σ hσ
  have hσ : σ ∈ vietorisRipsLt X r := hσ
  obtain ⟨p, hp⟩ := hσ.1
  exact ⟨q p, fun x hx => hstep x p (hσ.2 x hx p hp)⟩

/-- At an open Čech scale, separability of a partition constant on open balls suffices
for the barycentric map to be a homotopy equivalence. -/
theorem toThickening_openCech_homotopyEquiv_of_open_separable_partition {r : ℝ}
    (hr : 0 < r) {J : Type u} (q : X → J) (hstep : ∀ x y, dist x y < r → q x = q y)
    (hqs : ∀ j, SeparableSpace {x | q x = j}) :
    ∃ e : (cechLtComplex X hr).Realization ≃ₕ ComplexThickening (cechLtComplex X hr),
      e.toFun = ComplexThickening.toThickening (cechLtComplex X hr) := by
  refine toThickening_homotopyEquiv_of_open_separable_partition _ (show 0 ≤ 2 * r by positivity)
    (fun _ hσ => dist_le_of_mem_cechLt hσ) (open_face_cover_cechLt hr)
    q (isOpen_fiber_of_eq_of_dist_lt q hr hstep) hqs ?_
  intro σ hσ
  obtain ⟨_, c, hc⟩ := mem_cechLt.mp (show σ ∈ cechLt X r from hσ)
  exact ⟨q c, fun x hx => hstep x c (by simpa only [mem_ball, dist_comm c x] using hc x hx)⟩

private theorem small_family_of_finite_membership_patterns {ι Z : Type u}
    (U : ι → Set Z) (P : ι → Finset (Set ι)) (τ : Finset ι) (hτ : τ.Nonempty)
    (hP : ∀ a ∈ τ, ∀ x ∈ U a, {i | x ∈ U i} ∈ P a) {d : ℝ} (hd : 0 ≤ d) :
    ∃ T ⊆ τ, T.Nonempty ∧ (⋂ i ∈ T, U i) ⊆ (⋂ i ∈ τ, U i) ∧
      (∑ i ∈ T, d / ((P i).card + 1)) ≤ d := by
  obtain ⟨a, ha, hmin⟩ := τ.exists_min_image (fun i => (P i).card) hτ
  let M := (P a).filter (fun v => ∃ i ∈ τ, i ∉ v)
  have hmiss (v : M) : ∃ i ∈ τ, i ∉ (v : Set ι) := (Finset.mem_filter.mp v.2).2
  choose b hb hbx using hmiss
  let T := insert a (M.attach.image b)
  have hT : T ⊆ τ := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hi
      exact hb x
  have hcard : T.card ≤ (P a).card + 1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact (Finset.card_image_le (s := M.attach)).trans
      (Finset.card_attach.trans_le (Finset.card_le_card (Finset.filter_subset _ _)))
  refine ⟨T, hT, Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro x hx
    refine mem_iInter₂.mpr fun i hi => ?_
    by_contra hn
    let v : Set ι := {j | x ∈ U j}
    have hv : v ∈ M :=
      Finset.mem_filter.mpr ⟨hP a ha x (mem_iInter₂.mp hx a (Finset.mem_insert_self _ _)),
        ⟨i, hi, hn⟩⟩
    exact hbx ⟨v, hv⟩ (mem_iInter₂.mp hx _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨v, hv⟩, by simp, rfl⟩)))
  · calc
      (∑ i ∈ T, d / ((P i).card + 1)) ≤ ∑ _i ∈ T, d / ((P a).card + 1) :=
        Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_left hd (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (hmin i (hT hi)) 1)
      _ = (T.card : ℝ) * d / ((P a).card + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
      _ ≤ d := (div_le_iff₀ (by positivity)).mpr (by
        rw [mul_comm d]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hd)

private theorem budgeted_level_subfamily {ι Z : Type u} (level : ι → ℕ) (U : ι → Set Z)
    (P : ι → Finset (Set ι))
    (hP : ∀ a x, x ∈ U a → {i | level i = level a ∧ x ∈ U i} ∈ P a)
    (τ : Finset ι) (hτ : τ.Nonempty) :
    ∃ T ⊆ τ, T.Nonempty ∧ (⋂ i ∈ T, U i) ⊆ (⋂ i ∈ τ, U i) ∧
      ∑ i ∈ T, massDeficit (level i) / ((P i).card + 1) ≤ 1 := by
  let L := τ.image level
  let group (n : L) := τ.filter (fun i => level i = n)
  let V (n : L) (i : ι) : Set Z := {x | level i = n ∧ x ∈ U i}
  have hg (n : L) : (group n).Nonempty := by
    obtain ⟨i, hi, hn⟩ := Finset.mem_image.mp n.2
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
  have hP' (n : L) (a : ι) (ha : a ∈ group n) (x : Z) (hx : x ∈ V n a) :
      {i | x ∈ V n i} ∈ P a := by
    have ha' := (Finset.mem_filter.mp ha).2
    change {i | level i = (n : ℕ) ∧ x ∈ U i} ∈ P a
    rw [← ha']
    exact hP a x hx.2
  choose T hsub hne hhit hbudget using fun n : L =>
    small_family_of_finite_membership_patterns (V n) P (group n) (hg n) (hP' n)
      (show 0 ≤ massDeficit n by dsimp [massDeficit]; positivity)
  let S := L.attach.biUnion T
  have hlevel (n : L) (i : ι) (hi : i ∈ T n) : level i = n :=
    (Finset.mem_filter.mp (hsub n hi)).2
  have hdisj : (↑L.attach : Set L).PairwiseDisjoint T := by
    intro n hn m hm hnm
    exact Finset.disjoint_left.mpr fun i hi hj =>
      hnm (Subtype.ext ((hlevel n i hi).symm.trans (hlevel m i hj)))
  have hS : S ⊆ τ := by
    intro i hi
    obtain ⟨n, -, hn⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp (hsub n hn)).1
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hτ
    let n : L := ⟨level i, Finset.mem_image_of_mem _ hi⟩
    obtain ⟨j, hj⟩ := hne n
    exact ⟨j, Finset.mem_biUnion.mpr ⟨n, by simp, hj⟩⟩
  refine ⟨S, hS, hSne, ?_, ?_⟩
  · intro x hx
    refine mem_iInter₂.mpr fun i hi => ?_
    let n : L := ⟨level i, Finset.mem_image_of_mem _ hi⟩
    have hxn : x ∈ ⋂ j ∈ T n, V n j := mem_iInter₂.mpr fun j hj =>
      ⟨hlevel n j hj, mem_iInter₂.mp hx j (Finset.mem_biUnion.mpr ⟨n, by simp, hj⟩)⟩
    exact (mem_iInter₂.mp (hhit n hxn) i (Finset.mem_filter.mpr ⟨hi, rfl⟩)).2
  · have hs (n : L) : (∑ i ∈ T n, massDeficit (level i) / ((P i).card + 1)) ≤
        massDeficit n := by
      convert hbudget n using 1
      exact Finset.sum_congr rfl fun i hi => by rw [hlevel n i hi]
    dsimp [S]
    rw [Finset.sum_biUnion hdisj]
    calc
      (∑ n ∈ L.attach, ∑ i ∈ T n, massDeficit (level i) / ((P i).card + 1)) ≤
          ∑ n ∈ L.attach, massDeficit (n : ℕ) := Finset.sum_le_sum fun n _ => hs n
      _ = ∑ n ∈ L, massDeficit n := Finset.sum_attach _ _
      _ ≤ 1 := sum_massDeficit_le_one_of_injOn id L Function.injective_id.injOn

/-- A sequence of arbitrarily fine star-finite open covers gives a CW model for the
thickening. At each level, the finite stars give finitely many membership patterns
inside each open face set. -/
theorem cwType_thickening_of_fine_starFinite_open_covers
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    (hopen : ∀ σ : Finset X, σ ∈ K → ∃ U : Set X, IsOpen U ∧ (↑σ : Set X) ⊆ U ∧
      ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U → τ ∈ K)
    {J : Type u} (W : ℕ → J → Set X) (hWo : ∀ n j, IsOpen (W n j))
    (hWcov : ∀ n x, ∃ j, x ∈ W n j)
    (hstar : ∀ n j, {k | (W n j ∩ W n k).Nonempty}.Finite)
    (hmesh : ∀ ε > (0 : ℝ), ∃ n, ∀ j x y, x ∈ W n j → y ∈ W n j → dist x y < ε) :
    CWType (ComplexThickening K) := by
  let U (n : ℕ) (A : Finset J) : Set X := ⋃ j ∈ A, W n j
  let I (n : ℕ) := {A : Finset J // (U n A).Nonempty ∧
    ∀ σ : Finset X, σ.Nonempty → (↑σ : Set X) ⊆ U n A → σ ∈ K}
  let ι := Σ n, I n
  let V (i : ι) := U i.1 i.2.1
  let A (i : ι) := i.2.1
  let N (a : ι) := (A a).biUnion fun j => (hstar a.1 j).toFinset
  let matchPattern (n : ℕ) (B : Finset J) : Set ι := {i |
    i.1 = n ∧ ∃ j ∈ A i, j ∈ B}
  let P (a : ι) := (N a).powerset.image (matchPattern a.1)
  let ℓ (i : ι) := 1 - massDeficit i.1 / ((P i).card + 1)
  have hP (a : ι) (x : X) (hx : x ∈ V a) : {i | i.1 = a.1 ∧ x ∈ V i} ∈ P a := by
    let B := (N a).filter fun j => x ∈ W a.1 j
    refine Finset.mem_image.mpr ⟨B, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext i
    change (i.1 = a.1 ∧ ∃ j ∈ A i, j ∈ B) ↔ (i.1 = a.1 ∧ x ∈ V i)
    constructor
    · rintro ⟨hi, j, hj, hB⟩
      have hxj := (Finset.mem_filter.mp hB).2
      rw [← hi] at hxj
      exact ⟨hi, mem_iUnion₂.mpr ⟨j, hj, hxj⟩⟩
    · rintro ⟨hi, hxi⟩
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxi
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
      rw [hi] at hxj
      refine ⟨hi, j, hj, Finset.mem_filter.mpr ⟨?_, hxj⟩⟩
      exact Finset.mem_biUnion.mpr ⟨k, hk, (Set.Finite.mem_toFinset _).mpr ⟨x, hxk, hxj⟩⟩
  have hcov (σ : Finset X) (hσ : σ ∈ K) : ∃ i : ι, (↑σ : Set X) ⊆ V i := by
    obtain ⟨O, hO, hσO, hface⟩ := hopen σ hσ
    have hballs (x : σ) : ∃ ε > 0, ball (x : X) ε ⊆ O :=
      Metric.isOpen_iff.mp hO _ (hσO x.2)
    choose ε hε hball using hballs
    obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hσ).1
    have hne : (Finset.univ : Finset σ).Nonempty := ⟨⟨x, hx⟩, Finset.mem_univ _⟩
    let δ := (Finset.univ : Finset σ).inf' hne ε
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun y _ => hε y
    obtain ⟨n, hn⟩ := hmesh δ hδ
    choose j hj using fun y : σ => hWcov n (y : X)
    let B := σ.attach.image j
    have hσB : (↑σ : Set X) ⊆ U n B := fun y hy => mem_iUnion₂.mpr
      ⟨j ⟨y, hy⟩, Finset.mem_image.mpr ⟨⟨y, hy⟩, by simp, rfl⟩, hj _⟩
    have hBO : U n B ⊆ O := by
      intro y hy
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hz
      have hd : dist y a < ε a := (hn (j a) _ _ hyz (hj a)).trans_le
        (Finset.inf'_le ε (Finset.mem_univ a))
      exact hball a (mem_ball.mpr hd)
    exact ⟨⟨n, B, ⟨x, hσB hx⟩, fun S hS hSB => hface S hS (hSB.trans hBO)⟩, hσB⟩
  have hVo (i : ι) : IsOpen (V i) :=
    isOpen_iUnion fun j => isOpen_iUnion fun _ => hWo i.1 j
  have hb (τ : Finset ι) (hτ : τ.Nonempty) :
      ∃ T ⊆ τ, T.Nonempty ∧ (⋂ i ∈ T, V i) ⊆ (⋂ i ∈ τ, V i) ∧
        ∑ i ∈ T, (1 - ℓ i) ≤ 1 := by
    simpa only [ℓ, sub_sub_cancel] using
      budgeted_level_subfamily (fun i : ι => i.1) V P hP τ hτ
  obtain ⟨Y, hYo, hYne, hYcov, hYgood⟩ :=
    exists_goodCover_thickening_of_budgeted_subfamilies K hD hdiam V hVo
      (fun i => i.2.2.1) (fun i => i.2.2.2) hcov ℓ
      (fun i => sub_lt_self _ (by dsimp [massDeficit]; positivity)) hb
  exact cwType_thickening_of_goodCover Y hYo hYne hYcov hYgood

/-- A sequence of arbitrarily fine star-finite open covers upgrades the barycentric map
to a homotopy equivalence for a complex whose faces admit open enlargements by faces. -/
theorem toThickening_homotopyEquiv_of_fine_starFinite_open_covers
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    (hopen : ∀ σ : Finset X, σ ∈ K → ∃ U : Set X, IsOpen U ∧ (↑σ : Set X) ⊆ U ∧
      ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U → τ ∈ K)
    {J : Type u} (W : ℕ → J → Set X) (hWo : ∀ n j, IsOpen (W n j))
    (hWcov : ∀ n x, ∃ j, x ∈ W n j)
    (hstar : ∀ n j, {k | (W n j ∩ W n k).Nonempty}.Finite)
    (hmesh : ∀ ε > (0 : ℝ), ∃ n, ∀ j x y, x ∈ W n j → y ∈ W n j → dist x y < ε) :
    ∃ e : K.Realization ≃ₕ ComplexThickening K,
      e.toFun = ComplexThickening.toThickening K := by
  let := cwType_realization K
  let := cwType_thickening_of_fine_starFinite_open_covers K hD hdiam hopen W hWo hWcov hstar hmesh
  have h := toThickening_isWeakHomotopyEquivalence_of_open_face_cover K hD hdiam hopen
  exact ⟨h.homotopyEquiv, h.homotopyEquiv_toFun⟩

/-- Arbitrarily fine star-finite open covers give open Rips comparison at every positive scale. -/
theorem toThickening_openRips_homotopyEquiv_of_fine_starFinite_open_covers {r : ℝ}
    (hr : 0 < r) {J : Type u} (W : ℕ → J → Set X) (hWo : ∀ n j, IsOpen (W n j))
    (hWcov : ∀ n x, ∃ j, x ∈ W n j)
    (hstar : ∀ n j, {k | (W n j ∩ W n k).Nonempty}.Finite)
    (hmesh : ∀ ε > (0 : ℝ), ∃ n, ∀ j x y, x ∈ W n j → y ∈ W n j → dist x y < ε) :
    ∃ e : (vietorisRipsLtComplex X hr).Realization ≃ₕ
      ComplexThickening (vietorisRipsLtComplex X hr),
      e.toFun = ComplexThickening.toThickening (vietorisRipsLtComplex X hr) :=
  toThickening_homotopyEquiv_of_fine_starFinite_open_covers _ hr.le
    (fun _ hσ => dist_le_of_mem_vietorisRipsLt hσ) (open_face_cover_vietorisRipsLt hr)
    W hWo hWcov hstar hmesh

/-- Arbitrarily fine star-finite open covers give open Čech comparison at every positive scale. -/
theorem toThickening_openCech_homotopyEquiv_of_fine_starFinite_open_covers {r : ℝ}
    (hr : 0 < r) {J : Type u} (W : ℕ → J → Set X) (hWo : ∀ n j, IsOpen (W n j))
    (hWcov : ∀ n x, ∃ j, x ∈ W n j)
    (hstar : ∀ n j, {k | (W n j ∩ W n k).Nonempty}.Finite)
    (hmesh : ∀ ε > (0 : ℝ), ∃ n, ∀ j x y, x ∈ W n j → y ∈ W n j → dist x y < ε) :
    ∃ e : (cechLtComplex X hr).Realization ≃ₕ ComplexThickening (cechLtComplex X hr),
      e.toFun = ComplexThickening.toThickening (cechLtComplex X hr) :=
  toThickening_homotopyEquiv_of_fine_starFinite_open_covers _ (show 0 ≤ 2 * r by positivity)
    (fun _ hσ => dist_le_of_mem_cechLt hσ) (open_face_cover_cechLt hr) W hWo hWcov hstar hmesh

/-- Arbitrarily fine open partitions give a CW model for the metric thickening. -/
theorem cwType_thickening_of_fine_open_partitions
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    (hopen : ∀ σ : Finset X, σ ∈ K → ∃ U : Set X, IsOpen U ∧ (↑σ : Set X) ⊆ U ∧
      ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U → τ ∈ K)
    {J : Type u} (q : ℕ → X → J) (hqo : ∀ n j, IsOpen {x | q n x = j})
    (hmesh : ∀ ε > (0 : ℝ), ∃ n, ∀ x y, q n x = q n y → dist x y < ε) :
    CWType (ComplexThickening K) := by
  refine cwType_thickening_of_fine_starFinite_open_covers K hD hdiam hopen
    (fun n j => {x | q n x = j}) hqo (fun n x => ⟨q n x, rfl⟩) (fun n j => ?_) ?_
  · apply (Set.finite_singleton j).subset
    rintro k ⟨x, hxj, hxk⟩
    exact (show q n x = k from hxk).symm.trans (show q n x = j from hxj)
  · intro ε hε
    obtain ⟨n, hn⟩ := hmesh ε hε
    exact ⟨n, fun j x y hx hy => hn x y (hx.trans hy.symm)⟩

/-- For metric spaces admitting arbitrarily fine open partitions, the barycentric map is a
homotopy equivalence when every face admits an open enlargement by faces. -/
theorem toThickening_homotopyEquiv_of_fine_open_partitions
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    (hopen : ∀ σ : Finset X, σ ∈ K → ∃ U : Set X, IsOpen U ∧ (↑σ : Set X) ⊆ U ∧
      ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U → τ ∈ K)
    {J : Type u} (q : ℕ → X → J) (hqo : ∀ n j, IsOpen {x | q n x = j})
    (hmesh : ∀ ε > (0 : ℝ), ∃ n, ∀ x y, q n x = q n y → dist x y < ε) :
    ∃ e : K.Realization ≃ₕ ComplexThickening K,
      e.toFun = ComplexThickening.toThickening K := by
  let := cwType_realization K
  let := cwType_thickening_of_fine_open_partitions K hD hdiam hopen q hqo hmesh
  have h := toThickening_isWeakHomotopyEquivalence_of_open_face_cover K hD hdiam hopen
  exact ⟨h.homotopyEquiv, h.homotopyEquiv_toFun⟩

/-- Arbitrarily fine open partitions give open Rips realization comparison at any
positive scale. -/
theorem toThickening_openRips_homotopyEquiv_of_fine_open_partitions {r : ℝ}
    (hr : 0 < r) {J : Type u} (q : ℕ → X → J) (hqo : ∀ n j, IsOpen {x | q n x = j})
    (hmesh : ∀ ε > (0 : ℝ), ∃ n, ∀ x y, q n x = q n y → dist x y < ε) :
    ∃ e : (vietorisRipsLtComplex X hr).Realization ≃ₕ
      ComplexThickening (vietorisRipsLtComplex X hr),
      e.toFun = ComplexThickening.toThickening (vietorisRipsLtComplex X hr) :=
  toThickening_homotopyEquiv_of_fine_open_partitions _ hr.le
    (fun _ hσ => dist_le_of_mem_vietorisRipsLt hσ) (open_face_cover_vietorisRipsLt hr) q hqo hmesh

/-- Arbitrarily fine open partitions give open Čech realization comparison at any
positive scale. -/
theorem toThickening_openCech_homotopyEquiv_of_fine_open_partitions {r : ℝ}
    (hr : 0 < r) {J : Type u} (q : ℕ → X → J) (hqo : ∀ n j, IsOpen {x | q n x = j})
    (hmesh : ∀ ε > (0 : ℝ), ∃ n, ∀ x y, q n x = q n y → dist x y < ε) :
    ∃ e : (cechLtComplex X hr).Realization ≃ₕ ComplexThickening (cechLtComplex X hr),
      e.toFun = ComplexThickening.toThickening (cechLtComplex X hr) :=
  toThickening_homotopyEquiv_of_fine_open_partitions _ (show 0 ≤ 2 * r by positivity)
    (fun _ hσ => dist_le_of_mem_cechLt hσ) (open_face_cover_cechLt hr) q hqo hmesh

end MetricReconstruction
