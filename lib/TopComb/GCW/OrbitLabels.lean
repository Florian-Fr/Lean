module

public import TopComb.GCW.OrbitComplex
public import TopComb.GCW.OrbitAttachment

/-!
# The effect of taking orbits on disk labels

The disk family has label space the sum of the homogeneous spaces G/H.
The orbit map of an attachment acts by taking the quotient of each of these
labels. For an open path-connected normal subgroup this induces a bijection
on path components, hence an isomorphism on the cellular chain group.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology

namespace TopComb

open OrbitProjection

attribute [local instance] OrbitProjection.continuousSMul

namespace GCellAttachment

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  {A B : Set X} {n : ℕ} (N : Subgroup G) [N.Normal] [DiscreteTopology (G ⧸ N)]
  (c : GCellAttachment.{0, 0, 0} G A B n)

/-- On a homogeneous space the projection sends gH to the coset of gN. -/
def orbitCoset (j : c.ι) : G ⧸ c.isotropy j → (G ⧸ N) ⧸ (c.orbitAttachment N).isotropy j :=
  Quotient.lift (s := QuotientGroup.leftRel (c.isotropy j)) (fun g : G ↦ ((g : G ⧸ N) : (G ⧸ N) ⧸ (c.orbitAttachment N).isotropy j))
    (fun g h he ↦ QuotientGroup.eq.2
      ⟨_, QuotientGroup.leftRel_apply.1 he, by
        change ((g⁻¹ * h : G) : G ⧸ N) = _
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩)

/-- The quotient on labels of the disk family. -/
def orbitLabels : C(c.Labels, (c.orbitAttachment N).Labels) where
  toFun u := ⟨u.1, c.orbitCoset N u.1 u.2⟩
  continuous_toFun := by
    apply continuous_sigma
    intro j
    apply continuous_sigmaMk.comp
    apply (isQuotientMap_quotient_mk' (s := QuotientGroup.leftRel (c.isotropy j))).continuous_iff.2
    exact (QuotientGroup.continuous_mk (N := (c.orbitAttachment N).isotropy j)).comp (QuotientGroup.continuous_mk (N := N))

theorem orbitLabels_surjective : Function.Surjective (c.orbitLabels N) := by
  rintro ⟨j, r⟩
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective r
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨⟨j, g⟩, rfl⟩

theorem orbitLabels_discrete : DiscreteTopology (c.orbitAttachment N).Labels := by
  apply discreteTopology_iff_forall_isOpen.2
  intro S
  apply isOpen_sigma_iff.2
  intro j
  apply (isQuotientMap_quotient_mk' (s := QuotientGroup.leftRel ((c.orbitAttachment N).isotropy j))).isOpen_preimage.mp
  exact isOpen_discrete _

variable [IsTopologicalGroup G] [ContinuousSMul G X]

theorem orbitLabels_chart (x : CubeDisk n) (a : c.Labels) :
    ((c.orbitAttachment N).chart (x, c.orbitLabels N a)).1 = proj N (c.chart (x, a)).1 := by
  obtain ⟨j, q⟩ := a
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rfl

/-- Two labels with the same image lie on one N-orbit, hence are joined.
The centres of the disks identify the translating element without choosing
representatives for the images of the isotropy groups. -/
theorem orbitLabels_joined [PathConnectedSpace N]
    (a b : c.Labels) (h : c.orbitLabels N a = c.orbitLabels N b) : Joined a b := by
  let x := CubeDisk.center n
  have he : proj N (c.chart (x, a)).1 = proj N (c.chart (x, b)).1 := by
    rw [← c.orbitLabels_chart N, ← c.orbitLabels_chart N, h]
  obtain ⟨w, hw⟩ := (proj_eq N).1 he
  obtain ⟨j, q⟩ := b
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  let e : N → c.Labels := fun u ↦ ⟨j, ((u.val * g : G) : G ⧸ c.isotropy j)⟩
  have ce : Continuous e := continuous_sigmaMk.comp
    (QuotientGroup.continuous_mk.comp (continuous_subtype_val.mul continuous_const))
  have h0 : e 1 = ⟨j, g⟩ := by simp [e]
  have he' : c.chart (x, e w) = c.chart (x, a) := by
    apply Subtype.ext
    change (w.val * g) • c.charMap j x = _
    rw [mul_smul]
    exact hw
  have hi (p : c.Labels) : (x, p) ∈ (DiskFamily.boundary c.Labels n)ᶜ := by
    change ‖(x : Fin n → ℝ)‖ ≠ 1
    rw [CubeDisk.norm_center]
    exact zero_ne_one
  have h1 : e w = a := congrArg Prod.snd (c.chart_inj (hi _) (hi _) he')
  rw [← h0, ← h1]
  exact (PathConnectedSpace.joined w 1).map ce

end GCellAttachment

end TopComb
