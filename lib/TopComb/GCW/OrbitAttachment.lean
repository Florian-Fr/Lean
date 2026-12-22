module

public import TopComb.GCW.OrbitExcision

/-!
# Relative homology of an equivariant cell attachment

The characteristic maps give an isomorphism on relative homology from the
family of disks relative to their boundaries to the new skeleton relative to
the old one. We apply the same radial homotopy to every disk in every orbit.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology Metric unitInterval

namespace TopComb

open OrbitExcision

namespace DiskFamily

/-- The radial deformation fixing the sphere and pushing the outer half onto it. -/
def push (n : ℕ) : C(I × CubeDisk n, CubeDisk n) where
  toFun p := ⟨radialPush 2⁻¹ p.1 (p.2 : Fin n → ℝ), mem_closedBall_zero_iff.2
    (norm_radialPush_le_one p.1 p.2.norm_le_one)⟩
  continuous_toFun := ((continuous_radialPush (by norm_num : (0 : ℝ) ≤ 2⁻¹)).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

variable {n : ℕ}

theorem push_zero (x : CubeDisk n) : push n (0, x) = x :=
  Subtype.ext (radialPush_zero _ _)

theorem push_fixed (t : I) (x : CubeDisk n) (h : ‖(x : Fin n → ℝ)‖ = 1) :
    push n (t, x) = x :=
  Subtype.ext (radialPush_of_norm_eq_one (by norm_num) (by norm_num) t h)

theorem push_shell (t : I) (x : CubeDisk n) (h : (2 : ℝ)⁻¹ < ‖(x : Fin n → ℝ)‖) :
    (2 : ℝ)⁻¹ < ‖(push n (t, x) : Fin n → ℝ)‖ :=
  h.trans_le (norm_le_norm_radialPush (by norm_num) (by norm_num) t x.norm_le_one)

theorem push_one (x : CubeDisk n) (h : (2 : ℝ)⁻¹ < ‖(x : Fin n → ℝ)‖) :
    ‖(push n (1, x) : Fin n → ℝ)‖ = 1 :=
  norm_radialPush_one (by norm_num) h.le

/-- Apply the radial homotopy to each disk. -/
def pushAll (T : Type) [TopologicalSpace T] (n : ℕ) :
    C(I × CubeDisk n × T, CubeDisk n × T) :=
  ⟨fun p ↦ (push n (p.1, p.2.1), p.2.2), by fun_prop⟩

variable {C : Type 1} [Category.{0} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

theorem isIso_shell (T : Type) [TopologicalSpace T] (n i : ℕ) :
    IsIso (TopPair.singularHomologyMap (enlarge (X := TopCat.of (CubeDisk n × T))
      (boundary_subset_shell T n)) R i) :=
  isIso_enlarge R i _ (pushAll T n) (fun _ ↦ Prod.ext (push_zero _) rfl)
    (fun t _ hx ↦ Prod.ext (push_fixed t _ hx) rfl) (fun t _ hx ↦ push_shell t _ hx)
    (fun _ hx ↦ push_one _ hx)

end DiskFamily

namespace GCellAttachment

open DiskFamily

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {A B : Set X} {n : ℕ} (c : GCellAttachment.{0, 0, 0} G A B n)

theorem exists_collar_deformation (hA : IsClosed A) :
    ∃ D : C(I × B, B), (∀ b, D (0, b) = b) ∧
      (∀ t, ∀ b ∈ previous A B, D (t, b) = b) ∧
      (∀ t, ∀ b ∈ c.collar, D (t, b) ∈ c.collar) ∧
      ∀ b ∈ c.collar, D (1, b) ∈ previous A B := by
  let k : c.ι → C(I × CubeDisk n, X) := fun j ↦ (c.charMap j).comp (push n)
  obtain ⟨F, hF, -, hfix, hcell⟩ := c.exists_extend_prod hA (W := I) (fun p ↦ p.2)
    continuous_snd.continuousOn (fun _ _ _ _ ↦ rfl) k
    (fun j g hg p ↦ c.smul_charMap j g hg _) (fun j t x hx ↦
      congrArg (c.charMap j) (push_fixed t x hx))
  have hFB : ∀ t, ∀ b ∈ B, F (t, b) ∈ B := by
    intro t b hb
    by_cases ha : b ∈ A
    · rw [hfix t b ha]
      exact hb
    obtain ⟨j, g, x, -, rfl⟩ := c.exists_eq b hb ha
    rw [hcell]
    exact c.smul_charMap_mem _ _ _
  let D : C(I × B, B) := ⟨fun p ↦ ⟨F (p.1, p.2), hFB p.1 _ p.2.2⟩,
    (continuousOn_univ_prod_iff.1 hF).subtype_mk _⟩
  have hf : ∀ t, ∀ b ∈ previous A B, D (t, b) = b :=
    fun t b hb ↦ Subtype.ext (hfix t _ hb)
  have hd (t : I) (p : CubeDisk n × c.Labels) :
      D (t, c.chart p) = c.chart (push n (t, p.1), p.2) := by
    obtain ⟨x, j, q⟩ := p
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Subtype.ext (hcell j t g x)
  refine ⟨D, ?_, hf, ?_, ?_⟩
  · intro b
    by_cases hb : b ∈ previous A B
    · exact hf 0 b hb
    obtain ⟨p, -, rfl⟩ := c.chart_surj hb
    rw [hd, push_zero]
  · rintro t b (hb | ⟨p, hp, rfl⟩)
    · rw [hf t _ hb]
      exact .inl hb
    rw [hd, c.chart_collar]
    exact push_shell t _ hp
  · rintro b (hb | ⟨p, hp, rfl⟩)
    · rwa [hf 1 _ hb]
    rw [hd, c.chart_mem_iff]
    exact push_one _ hp

/-- The map from a family of disks to an equivariant cell attachment as a map of pairs. -/
def chartMap : pair c.Labels n ⟶ TopPair.ofSubset (X := TopCat.of B) (previous A B) :=
  RelativeSuspension.subsetMap (TopCat.ofHom c.chart) fun p hp ↦ (c.chart_mem_iff p).2 hp

variable {C : Type 1} [Category.{0} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

/-- Relative homology of the attachment is computed by the family of disks. -/
theorem chartMap_isIso (hA : IsClosed A) (i : ℕ) :
    IsIso (TopPair.singularHomologyMap c.chartMap R i) := by
  obtain ⟨D, h0, hfix, hm, h1⟩ := c.exists_collar_deformation hA
  exact isIso_relative R i (TopCat.ofHom c.chart) _ (isClosed_boundary _ _)
    (hA.preimage continuous_subtype_val) (isOpen_shell _ _) (c.isOpen_collar hA)
    (boundary_subset_shell _ _) subset_union_left (c.isOpenEmbedding_interiorChart hA).isEmbedding
    c.chart_surj c.chart_collar (isIso_shell R _ _ _)
    (isIso_enlarge R i _ D h0 hfix hm h1)

end GCellAttachment

end TopComb
