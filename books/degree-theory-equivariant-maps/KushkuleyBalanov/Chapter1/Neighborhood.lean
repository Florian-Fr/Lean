module

public import KushkuleyBalanov.Chapter1.Dimension
public import TopComb.TransformationGroups.UniversalSpace

/-!
# Chapter 1, §1.3. Equivariant neighborhood extension

For a compact group, a G-ENR is a neighborhood extensor for closed invariant subsets of
normal G-spaces. Apply Tietze–Gleason to the coordinates of the embedding and retract over
the preimage of the given neighborhood.
-/

@[expose] public section

noncomputable section

open Set Topology TopComb

namespace KushkuleyBalanov

variable {G X Y : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace Y] [MulAction G Y]

/-- For nonempty spaces the neighborhood retraction can also be represented by a function
on the entire orthogonal representation, continuous and equivariant on the neighborhood. -/
theorem isGENR_iff [Nonempty Y] : IsGENR G Y ↔ IsOrthogonalNeighborhoodRetract G Y := by
  classical
  constructor
  · rintro ⟨n, ρ, e, hρ, he, heG, U, ho, h, hi, r, hr, hrG⟩
    let R (z : EuclideanSpace ℝ (Fin n)) := if hz : z ∈ U then r ⟨z, hz⟩ else Classical.arbitrary Y
    refine ⟨n, ρ, e, U, R, hρ, he, heG, ho, h, hi, ?_, ?_, ?_⟩
    · apply continuousOn_iff_continuous_domRestrict.mpr
      exact r.continuous.congr (fun z => by simp [R, Set.domRestrict, z.property])
    · intro y
      simp only [R, dite_eq_left (h (mem_range_self y)), hr]
    · intro g z hz
      simpa only [R, dite_eq_left hz, dite_eq_left (hi g z hz)] using hrG g ⟨z, hz⟩
  · rintro ⟨n, ρ, e, U, r, hρ, he, heG, ho, h, hi, hc, hr, hrG⟩
    exact ⟨n, ρ, e, hρ, he, heG, U, ho, h, hi, ⟨_, hc.domRestrict⟩, hr,
      fun g z => hrG g z z.2⟩

section Extension

variable [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [NormalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- Equivariant neighborhood extension into a G-ENR, the local conclusion of Theorem 1.3
for such targets. There are no dimension or orbit type assumptions on the source. -/
theorem IsGENR.exists_extension (h : IsGENR G Y) {A : Set X} (ha : IsClosed A)
    (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A) (f : C(A, Y))
    (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (U : Set X) (_ : IsOpen U) (hu : A ⊆ U) (hiu : ∀ g : G, ∀ a ∈ U, g • a ∈ U)
      (F : C(U, Y)), (∀ g : G, ∀ x : U, F ⟨g • (x : X), hiu g x x.2⟩ = g • F x) ∧
        ∀ a : A, F (Set.inclusion hu a) = f a := by
  classical
  obtain ⟨n, ρ, e, hρ, he, heG, V, ho, h, hinv, r, hr, hrG⟩ := h
  let φ (x : X) := if hx : x ∈ A then e (f ⟨x, hx⟩) else 0
  have hφ (x : X) (hx : x ∈ A) : φ x = e (f ⟨x, hx⟩) := dite_eq_left hx
  have hφc : ContinuousOn φ A := continuousOn_iff_continuous_domRestrict.mpr
    ((he.continuous.comp f.continuous).congr (fun x => (hφ x x.2).symm))
  obtain ⟨L, hL, hLA⟩ := exists_orthogonal_extension ρ hρ ha hi hφc
    fun g x hx => by rw [hφ _ (hi g x hx), hφ x hx, hf g ⟨x, hx⟩, heG]
  have hLf (a : A) : L a = e (f a) := (hLA a.2).trans (hφ a a.2)
  have hu : A ⊆ L ⁻¹' V := fun x hx => h ⟨f ⟨x, hx⟩, (hLf ⟨x, hx⟩).symm⟩
  have hiu : ∀ g : G, ∀ x ∈ L ⁻¹' V, g • x ∈ L ⁻¹' V := fun g x hx => by
    rw [mem_preimage, hL]
    exact hinv g _ hx
  let j : C(L ⁻¹' V, V) := ⟨fun x => ⟨L x, x.2⟩,
    (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨_, ho.preimage L.continuous, hu, hiu, r.comp j, fun g x => ?_, fun a => ?_⟩
  · exact (congrArg r (Subtype.ext (hL g x))).trans (hrG g (j x))
  · exact (congrArg r (Subtype.ext (hLf a))).trans (hr (f a))

end Extension

end KushkuleyBalanov
