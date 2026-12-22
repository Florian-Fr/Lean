module

public import TopComb.GCW.OrbitCohomology

/-!
# The ordinary CW structure on the full orbit pair

Exercise II.1.17.2 of tom Dieck's *Transformation Groups*. The cells of the
orbit pair are indexed by the original equivariant cells. We use the actual
orbit space, with its quotient topology, as the ambient space.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  {A B : Set X} {n : ℕ}

namespace OrbitProjection

/-- Projection to full orbits. -/
def full (G : Type) [Group G] {X : Type} [MulAction G X] : X → orbitRel.Quotient G X :=
  Quotient.mk _

omit [TopologicalSpace G] [TopologicalSpace X] in
theorem full_preimage {S : Set X} (h : ∀ g : G, ∀ x ∈ S, g • x ∈ S) :
    full G ⁻¹' (full G '' S) = S := by
  ext x
  refine ⟨fun ⟨y, hy, e⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  obtain ⟨g, rfl⟩ : ∃ g : G, g • y = x := Quotient.exact e.symm
  exact h g _ hy

omit [TopologicalSpace G] in
theorem full_closed {S : Set X} (h : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (hs : IsClosed S) :
    IsClosed (full G '' S) := by
  apply (isQuotientMap_iff_isClosed.1 (show IsQuotientMap (full G : X → _) from
    isQuotientMap_quotient_mk')).2 _ |>.2
  rwa [full_preimage h]

omit [TopologicalSpace G] [TopologicalSpace X] in
theorem full_smul (g : G) (x : X) : full G (g • x) = full G x :=
  Quotient.sound (s := orbitRel G X) ⟨g, rfl⟩

end OrbitProjection

open OrbitProjection

/-- The ordinary disks attached on passage to full orbits. -/
def GCellAttachment.fullAttachment (c : GCellAttachment.{0, 0, 0} G A B n) :
    GCellAttachment.{0, 0, 0} Unit (full G '' A) (full G '' B) n where
  ι := c.ι
  isotropy _ := ⊤
  isClosed_isotropy _ := isClosed_univ
  charMap j := ⟨fun x ↦ full G (c.charMap j x), continuous_quotient_mk'.comp (c.charMap j).continuous⟩
  smul_charMap _ _ _ _ := rfl
  subset := image_mono c.subset
  smul_mem_base _ _ hx := hx
  smul_charMap_mem j _ x := ⟨_, c.charMap_mem j x, rfl⟩
  charMap_mem_base j x hx := ⟨_, c.charMap_mem_base j x hx, rfl⟩
  charMap_notMem_base j x hx h := by
    have h' : c.charMap j x ∈ full G ⁻¹' (full G '' A) := h
    rw [full_preimage c.smul_mem_base] at h'
    exact c.charMap_notMem_base j x hx h'
  injective := by
    intro j k _ _ x y hx hy e
    obtain ⟨g, hg⟩ : ∃ g : G, g • c.charMap k y = c.charMap j x :=
      Quotient.exact (show full G (c.charMap j x) = full G (c.charMap k y) from e)
    obtain ⟨hj, he, -⟩ := c.injective hx hy ((one_smul G _).trans hg.symm)
    exact ⟨hj, he, Subgroup.mem_top _⟩
  exists_eq := by
    rintro _ ⟨x, hx, rfl⟩ h
    obtain ⟨j, g, y, hy, rfl⟩ := c.exists_eq x hx (fun ha ↦ h ⟨x, ha, rfl⟩)
    exact ⟨j, (), y, hy, (full_smul g _).symm⟩
  isClosed_of := by
    intro S hs hA hcell
    apply (isQuotientMap_iff_isClosed.1 (show IsQuotientMap (full G : X → _) from
      isQuotientMap_quotient_mk')).2 _ |>.2
    apply c.isClosed_of
    · have hb := preimage_mono (f := full G) hs
      rw [full_preimage (fun g x hx ↦ c.smul_mem (g := g) hx)] at hb
      exact hb
    · have h := hA.preimage (show Continuous (full G : X → _) from continuous_quotient_mk')
      rw [preimage_inter, full_preimage c.smul_mem_base] at h
      exact h
    · intro j
      have h := (hcell j).preimage (show Continuous (fun p : G × CubeDisk n ↦ ((), p.2)) from
        continuous_const.prodMk continuous_snd)
      simpa only [mem_preimage, full_smul] using
        (show IsClosed {p : G × CubeDisk n | full G (c.charMap j p.2) ∈ S} from h)

namespace RelGCWComplex

variable (K : RelGCWComplex.{0, 0} G B A)

/-- Full orbits as a complex for the trivial group. -/
def fullOrbitComplex : RelGCWComplex Unit (full G '' B) (full G '' A) where
  skeletonLT i := full G '' K.skeletonLT i
  skeletonLT_zero := by rw [K.skeletonLT_zero]
  isGCellAttachment i := ⟨(K.cells i).fullAttachment⟩
  isClosed_base := full_closed (fun g _ h ↦ K.smul_mem_base g h) K.isClosed_base
  iUnion_skeletonLT := by rw [← image_iUnion, K.iUnion_skeletonLT]
  isClosed_of_inter := by
    intro S hS h
    apply (isQuotientMap_iff_isClosed.1 (show IsQuotientMap (full G : X → _) from
      isQuotientMap_quotient_mk')).2 _ |>.2
    apply K.isClosed_of_inter
    · have hb := preimage_mono (f := full G) hS
      rw [full_preimage (fun g x hx ↦ K.smul_mem g hx)] at hb
      exact hb
    · intro i
      have h' := (h i).preimage (show Continuous (full G : X → _) from continuous_quotient_mk')
      rw [preimage_inter, full_preimage (fun g x hx ↦ K.smul_mem_skeletonLT g hx)] at h'
      exact h'

/-- **Exercise II.1.17.2.** The images of the skeleta are exactly the
skeleta of a relative CW structure on the orbit pair. -/
theorem orbitCW [T2Space (orbitRel.Quotient G X)] :
    ∃ _ : RelCWComplex (full G '' B) (full G '' A),
      ∀ i : ℕ, (RelCWComplex.skeletonLT (full G '' B) (i : ℕ∞) : Set _) =
        full G '' K.skeletonLT i := by
  have : ContinuousSMul Unit (orbitRel.Quotient G X) := ⟨continuous_snd⟩
  exact ⟨K.fullOrbitComplex.toRelCWComplex, K.fullOrbitComplex.coe_skeletonLT_toRelCWComplex⟩

end RelGCWComplex

end TopComb
