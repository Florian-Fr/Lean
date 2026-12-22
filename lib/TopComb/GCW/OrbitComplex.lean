module

public import TopComb.GCW.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Orbit complexes for open normal subgroups

T. tom Dieck, *Transformation Groups*, II(3.4). A normal subgroup N with discrete
quotient gives a relative G/N-complex on the orbit pair. We exhibit the cell
attachments explicitly. They have the original index sets and the images of
the original isotropy groups. A free action off the base descends to a free
action off the base.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

namespace OrbitProjection

variable {G X : Type} [Group G] [MulAction G X] (N : Subgroup G)

/-- Projection to N-orbits. -/
def proj (x : X) : MulAction.orbitRel.Quotient N X := Quotient.mk _ x

theorem proj_eq {x y : X} : proj N x = proj N y ↔ ∃ n : N, (n : G) • y = x :=
  ⟨Quotient.exact, fun h ↦ Quotient.sound (s := MulAction.orbitRel N X) h⟩

theorem preimage_image {S : Set X} (h : ∀ g : G, ∀ x ∈ S, g • x ∈ S) :
    proj N ⁻¹' (proj N '' S) = S := by
  ext x
  refine ⟨fun ⟨y, hy, e⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  obtain ⟨n, en⟩ := (proj_eq N).1 e.symm
  exact en ▸ h n y hy

theorem isClosed_image [TopologicalSpace X] {S : Set X}
    (h : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (hs : IsClosed S) :
    IsClosed (proj N '' S) := by
  apply (isQuotientMap_iff_isClosed.1 (show IsQuotientMap (proj N : X → _) from
    isQuotientMap_quotient_mk')).2 _ |>.2
  rwa [preimage_image N h]

variable [N.Normal]

theorem smul_proj (g : G) (x : X) : (g : G ⧸ N) • proj N x = proj N (g • x) := rfl

theorem continuousSMul [TopologicalSpace X] [TopologicalSpace G] [IsTopologicalGroup G]
    [ContinuousSMul G X] : ContinuousSMul (G ⧸ N) (MulAction.orbitRel.Quotient N X) := by
  refine ⟨((QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap
    (MulAction.isOpenQuotientMap_quotientMk (Γ := N) (T := X))).isQuotientMap.continuous_iff.2 ?_⟩
  exact continuous_quotient_mk'.comp continuous_smul

end OrbitProjection

open OrbitProjection

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  {A B : Set X} {n : ℕ} (N : Subgroup G) [N.Normal] [DiscreteTopology (G ⧸ N)]

namespace GCellAttachment

variable (c : GCellAttachment.{0, 0, 0} G A B n)

/-- Attaching equivariant cells commutes with passage to N-orbits. -/
def orbitAttachment :
    GCellAttachment.{0, 0, 0} (G ⧸ N) (proj N '' A) (proj N '' B) n where
  ι := c.ι
  isotropy j := (c.isotropy j).map (QuotientGroup.mk' N)
  isClosed_isotropy _ := isClosed_discrete _
  charMap j := ⟨fun x ↦ proj N (c.charMap j x), continuous_quotient_mk'.comp (c.charMap j).continuous⟩
  smul_charMap := by
    rintro j _ ⟨g, hg, rfl⟩ x
    exact congrArg (proj N) (c.smul_charMap j g hg x)
  subset := image_mono c.subset
  smul_mem_base := by
    rintro q _ ⟨x, hx, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g • x, c.smul_mem_base g x hx, rfl⟩
  smul_charMap_mem := by
    intro j q x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨_, c.smul_charMap_mem j g x, rfl⟩
  charMap_mem_base j x hx := ⟨_, c.charMap_mem_base j x hx, rfl⟩
  charMap_notMem_base j x hx h := by
    have h' : c.charMap j x ∈ proj N ⁻¹' (proj N '' A) := h
    rw [preimage_image N c.smul_mem_base] at h'
    exact c.charMap_notMem_base j x hx h'
  injective := by
    intro j k q r x y hx hy e
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective r
    obtain ⟨a, ha⟩ := (proj_eq N (x := g • c.charMap j x) (y := h • c.charMap k y)).1 e
    rw [smul_smul] at ha
    obtain ⟨hjk, hxy, hu⟩ := c.injective hx hy ha.symm
    refine ⟨hjk, hxy, _, hu, ?_⟩
    change ((g⁻¹ * (a.val * h) : G) : G ⧸ N) = _
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      (QuotientGroup.eq_one_iff _).2 a.2, one_mul]
  exists_eq := by
    rintro _ ⟨y, hy, rfl⟩ h
    obtain ⟨j, g, x, hx, rfl⟩ := c.exists_eq y hy (fun ha ↦ h ⟨y, ha, rfl⟩)
    exact ⟨j, g, x, hx, rfl⟩
  isClosed_of := by
    intro S hs hA hcell
    apply (isQuotientMap_iff_isClosed.1 (show IsQuotientMap (proj N : X → _) from
      isQuotientMap_quotient_mk')).2 _ |>.2
    apply c.isClosed_of
    · have hb := preimage_mono (f := proj N) hs
      rw [preimage_image N (fun g x hx ↦ c.smul_mem (g := g) hx)] at hb
      exact hb
    · have h := hA.preimage (show Continuous (proj N : X → _) from continuous_quotient_mk')
      rw [preimage_inter, preimage_image N c.smul_mem_base] at h
      exact h
    · intro j
      exact (hcell j).preimage ((QuotientGroup.continuous_mk.comp continuous_fst).prodMk
        continuous_snd)

end GCellAttachment

namespace RelGCWComplex

variable (K : RelGCWComplex.{0, 0} G B A)

/-- The orbit pair as a relative complex for the quotient group. -/
def orbitComplex : RelGCWComplex (G ⧸ N) (proj N '' B) (proj N '' A) where
  skeletonLT i := proj N '' K.skeletonLT i
  skeletonLT_zero := by rw [K.skeletonLT_zero]
  isGCellAttachment i := ⟨(K.cells i).orbitAttachment N⟩
  isClosed_base := isClosed_image N (fun g _ h ↦ K.smul_mem_base g h) K.isClosed_base
  iUnion_skeletonLT := by rw [← image_iUnion, K.iUnion_skeletonLT]
  isClosed_of_inter := by
    intro S hS h
    apply (isQuotientMap_iff_isClosed.1 (show IsQuotientMap (proj N : X → _) from
      isQuotientMap_quotient_mk')).2 _ |>.2
    apply K.isClosed_of_inter
    · have hb := preimage_mono (f := proj N) hS
      rw [preimage_image N (fun g x hx ↦ K.smul_mem g hx)] at hb
      exact hb
    · intro i
      have h' := (h i).preimage (show Continuous (proj N : X → _) from continuous_quotient_mk')
      rw [preimage_inter, preimage_image N (fun g x hx ↦ K.smul_mem_skeletonLT g hx)] at h'
      exact h'

theorem orbitComplex_skeletonLT (i : ℕ) :
    (K.orbitComplex N).skeletonLT i = proj N '' K.skeletonLT i := rfl

omit [DiscreteTopology (G ⧸ N)] [TopologicalSpace G] [TopologicalSpace X] in
theorem orbit_free (hfree : ∀ x ∈ B, x ∉ A → MulAction.stabilizer G x = ⊥) :
    ∀ y ∈ proj N '' B, y ∉ proj N '' A → MulAction.stabilizer (G ⧸ N) y = ⊥ := by
  rintro _ ⟨x, hx, rfl⟩ hy
  refine bot_unique fun q hq ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha⟩ := (proj_eq N (x := g • x) (y := x)).1 hq
  have h : a.val⁻¹ * g ∈ MulAction.stabilizer G x := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← ha, inv_smul_smul]
  rw [hfree x hx (fun h ↦ hy ⟨x, h, rfl⟩), Subgroup.mem_bot, inv_mul_eq_one] at h
  exact (QuotientGroup.eq_one_iff g).2 (h ▸ a.2)

end RelGCWComplex

end TopComb
