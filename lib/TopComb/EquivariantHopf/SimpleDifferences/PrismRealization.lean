module

public import TopComb.EquivariantHopf.SimpleDifferences.PrismRelation
public import TopComb.GCW.RealizationDisk

/-!
# Realization of homotopy classes on the boundary of a prism

T. tom Dieck, *Transformation Groups*, II(3.13)(iv), for one cell. Let `Z` be a path connected
`n`-simple space, `n = d + 2 ≥ 2`, and `g : Dⁿ → Z`. Every element of `πₙ(Z)` is the class of a map
on `∂(I × Dⁿ)` which is `g` on `{0} × Dⁿ` and on `{1} × Dⁿ` a map `f` with the same boundary values,
and which is constant in the direction of `I` on `I × Sⁿ⁻¹`
(`TopComb.SimpleTarget.exists_disk_realization`). The reason is that `{0} × Dⁿ ∪ I × Sⁿ⁻¹` is
contractible and that homotopies can be extended from it.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti TauCeti.RelHomotopyGroup unitInterval CategoryTheory
open scoped Topology.Homotopy

namespace TopComb.SimpleTarget

variable (d : ℕ)

theorem diskRim_hep : HasHomotopyExtensionProperty (diskRim d) :=
  RelGCWComplex.PairDifference.disk_hep (d + 2)

/-- The box `{0} × Dⁿ ∪ I × Sⁿ⁻¹`. -/
def diskBox : Set (I × TopCat.disk.{0} (d + 2)) := {p | p.1 = 0 ∨ p.2 ∈ diskRim d}

theorem isClosed_diskRim : IsClosed (diskRim d) := by
  have : diskRim d = (fun z ↦ ‖(diskHomeomorphClosedBall (d + 2) z : Fin (d + 2) → ℝ)‖) ⁻¹' {1} :=
    Set.ext fun z ↦ (norm_diskHomeomorphClosedBall_eq_one_iff z).symm
  rw [this]
  exact isClosed_singleton.preimage (by fun_prop)

instance : ContractibleSpace (I × TopCat.disk.{0} (d + 2)) :=
  ((diskPrismHomeomorph d).symm.trans (diskHomeomorphCube (d + 3)) :
    I × TopCat.disk.{0} (d + 2) ≃ₜ (Fin (d + 3) → I)).contractibleSpace

/-- The box is contractible, since it is a retract of `I × Dⁿ`. -/
instance contractibleSpace_diskBox : ContractibleSpace (diskBox d) := by
  obtain ⟨r, hr, hr'⟩ := (diskRim_hep d).exists_retraction
  let ρ : C(I × TopCat.disk.{0} (d + 2), diskBox d) :=
    ⟨fun z ↦ ⟨r z, mem_cylinderExtensionDomain_iff.1 (hr z)⟩, by fun_prop⟩
  let i : C(diskBox d, I × TopCat.disk.{0} (d + 2)) := ContinuousMap.subtypeVal _
  refine (contractible_iff_id_nullhomotopic _).2 ?_
  have h : ContinuousMap.id (diskBox d) = ρ.comp ((ContinuousMap.id _).comp i) :=
    ContinuousMap.ext fun z ↦ Subtype.ext (hr' z.1 (mem_cylinderExtensionDomain_iff.2 z.2)).symm
  rw [h]
  exact ((id_nullhomotopic _).comp_left i).comp_right ρ

variable {d}
variable {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z]
  (hZ : TopologicalSpace.IsNSimple (d + 2) Z) (z₀ : Z)

/-- **tom Dieck II(3.13)(iv), for one cell.** Given `g : Dⁿ → Z` and an element `v` of `πₙ(Z)`,
there are a map `f : Dⁿ → Z` with the boundary values of `g` and a map `u` on `∂(I × Dⁿ)` which is
given by `g` on `{0} × Dⁿ`, by `f` on `{1} × Dⁿ` and by `(t, x) ↦ g(x)` on `I × Sⁿ⁻¹`, and whose
class is `v`. -/
theorem exists_disk_realization (g : C(TopCat.disk.{0} (d + 2), Z)) (v : π_ (d + 2) Z z₀) :
    ∃ f : C(TopCat.disk.{0} (d + 2), Z), (∀ x ∈ diskRim d, f x = g x) ∧
      ∃ u : C((RelativeSuspension.pair (diskRim d)).snd, Z),
        (∀ x h, u ⟨(0, x), h⟩ = g x) ∧ (∀ x h, u ⟨(1, x), h⟩ = f x) ∧
        (∀ t, ∀ x ∈ diskRim d, ∀ h, u ⟨(t, x), h⟩ = g x) ∧
        sphereValue hZ z₀ (.mk (u.comp (prismSphereMap d))) = v := by
  let V := (RelativeSuspension.pair (diskRim d)).snd
  obtain ⟨w, hw⟩ : ∃ w, sphereValue hZ z₀ (.mk w) = v := by
    obtain ⟨ξ, hξ⟩ := (sphereValue hZ z₀).surjective v
    induction ξ using Quotient.inductionOn with
    | _ w => exact ⟨w, hξ⟩
  let u₀ : C(V, Z) := w.comp ((prismSphere d).symm : C(V, _))
  have hu₀ : u₀.comp (prismSphereMap d) = w :=
    ContinuousMap.ext fun x ↦ congrArg w ((prismSphere d).symm_apply_apply x)
  have hB {z : I × TopCat.disk.{0} (d + 2)} (hz : z ∈ diskBox d) :
      z ∈ RelativeSuspension.base (diskRim d) := hz.imp id .inr
  -- On the box the given map is homotopic to the wanted one.
  let j : C(diskBox d, Z) := u₀.comp ⟨fun z ↦ ⟨z.1, hB z.2⟩, by fun_prop⟩
  let j' : C(diskBox d, Z) := g.comp ⟨fun z ↦ z.1.2, by fun_prop⟩
  have hj : j.Homotopic j' := by
    obtain ⟨z₁, h₁⟩ := (id_nullhomotopic (diskBox d)).comp_right j
    obtain ⟨z₂, h₂⟩ := (id_nullhomotopic (diskBox d)).comp_right j'
    exact h₁.trans (((ContinuousMap.homotopic_const_iff).2
      (PathConnectedSpace.joined z₁ z₂)).trans h₂.symm)
  obtain ⟨H⟩ := hj
  -- Extend the homotopy over the top disk.
  have hr (x : diskRim d) : ((1, x.1) : I × TopCat.disk.{0} (d + 2)) ∈ diskBox d := .inr x.2
  let r : C(diskRim d, diskBox d) := ⟨fun x ↦ ⟨(1, x.1), hr x⟩, by fun_prop⟩
  let h : C(I × diskRim d, Z) := ⟨fun z ↦ H (z.1, r z.2), by fun_prop⟩
  let top : C(TopCat.disk.{0} (d + 2), V) := ⟨fun x ↦ ⟨(1, x), .inr (.inl rfl)⟩, by fun_prop⟩
  obtain ⟨L, hL, hL'⟩ := (diskRim_hep d).exists_extension (u₀.comp top) h
    fun x ↦ H.map_zero_left _
  let f : C(TopCat.disk.{0} (d + 2), Z) := ⟨fun x ↦ L (1, x), by fun_prop⟩
  -- Glue the two homotopies.
  classical
  let M : I × V → Z := fun z ↦
    if hz : z.2.1 ∈ diskBox d then H (z.1, ⟨z.2.1, hz⟩) else L (z.1, z.2.1.2)
  have hM₁ (s : I) (z : V) (hz : z.1 ∈ diskBox d) : M (s, z) = H (s, ⟨z.1, hz⟩) :=
    dite_eq_left hz
  have hM₂ (s : I) (z : V) (hz : z.1.1 = 1) : M (s, z) = L (s, z.1.2) := by
    by_cases hz' : z.1 ∈ diskBox d
    · refine (hM₁ s z hz').trans ?_
      have hx : z.1.2 ∈ diskRim d := by
        rcases hz' with h | h
        · exact absurd (h.symm.trans hz) (by norm_num)
        · exact h
      refine Eq.trans (congrArg (fun q ↦ H (s, q)) (Subtype.ext ?_)) (hL' s ⟨_, hx⟩).symm
      exact Prod.ext hz rfl
    · exact dite_eq_right hz'
  have hcM : Continuous M := by
    let iV : C(V, I × TopCat.disk.{0} (d + 2)) := ContinuousMap.subtypeVal _
    have h₁ : ContinuousOn M {z | iV z.2 ∈ diskBox d} := by
      refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr
        (f := fun z : {z : I × V | iV z.2 ∈ diskBox d} ↦ H (z.1.1, ⟨iV z.1.2, z.2⟩)) ?_
          fun z ↦ (hM₁ _ _ z.2).symm)
      fun_prop
    have h₂ : ContinuousOn M {z | (iV z.2).1 = 1} := by
      refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr
        (f := fun z : {z : I × V | (iV z.2).1 = 1} ↦ L (z.1.1, (iV z.1.2).2)) ?_
          fun z ↦ (hM₂ _ _ z.2).symm)
      fun_prop
    have hc₁ : IsClosed {z : I × V | iV z.2 ∈ diskBox d} :=
      ((isClosed_singleton.preimage continuous_fst).union
        ((isClosed_diskRim d).preimage continuous_snd)).preimage (by fun_prop)
    have hc₂ : IsClosed {z : I × V | (iV z.2).1 = 1} :=
      isClosed_singleton.preimage (by fun_prop : Continuous fun z : I × V ↦ (iV z.2).1)
    rw [← continuousOn_univ]
    convert h₁.union_of_isClosed h₂ hc₁ hc₂
    refine (eq_univ_of_forall fun z ↦ ?_).symm
    rcases z.2.2 with h | h | h
    exacts [.inl (.inl h), .inr h, .inl (.inr h)]
  let u : C(V, Z) := ⟨fun z ↦ M (1, z), by fun_prop⟩
  have hu (z : V) (hz : z.1 ∈ diskBox d) : u z = g z.1.2 :=
    (hM₁ 1 z hz).trans (H.map_one_left _)
  refine ⟨f, fun x hx ↦ (hL' 1 ⟨x, hx⟩).trans (H.map_one_left _), u, fun x h ↦ hu _ (.inl rfl),
    fun x h ↦ hM₂ 1 _ rfl, fun t x hx h ↦ hu _ (.inr hx), ?_⟩
  have key : u₀.Homotopic u := ⟨{
    toFun := M
    continuous_toFun := hcM
    map_one_left := fun _ ↦ rfl
    map_zero_left := fun z ↦ by
      by_cases hz : z.1 ∈ diskBox d
      · exact (hM₁ 0 z hz).trans (H.map_zero_left _)
      · have h1 : z.1.1 = 1 := by
          rcases z.2 with h | h | h
          · exact absurd (.inl h) hz
          · exact h
          · exact absurd (.inr h) hz
        exact (hM₂ 0 z h1).trans ((hL _).trans
          (congrArg u₀ (Subtype.ext (Prod.ext h1.symm rfl)))) }⟩
  rw [← hw, ← hu₀]
  exact congrArg _ (ContinuousMap.FreeHomotopySet.mk_eq_mk_iff.2
    (key.symm.comp (.refl (prismSphereMap d))))

end TopComb.SimpleTarget
