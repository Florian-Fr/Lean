module

public import TopComb.BurnsideRing.Congruences
public import TopComb.EquivariantHomotopy.PicardRealization.FixedHomology
public import TopComb.EquivariantHomotopy.StableStem.DegreeSum
public import TopComb.EquivariantHomotopy.StableStem.PermutationRep

/-!
# A sphere on which the Burnside ring acts

Let `G` be a finite group, `S₀` the disjoint union of all homogeneous spaces `G/H` and
`V = ℂ ⊕ ℂ^{S₀}`. Each subgroup of `G` is an isotropy group of `V`, so that `dim V^H` is strictly
decreasing in `H`. For each element `a` of the Burnside ring `A(G)` there is a pointed self-map of
the sphere `S^V` with the degrees `deg f^H = φ_H(a)` for all subgroups `H`: the elements `a` with
this property form a subgroup of `A(G)`, and it contains `[G/K]` by the construction with the index
map of `G/K ⊆ V` (T. tom Dieck, *Transformation Groups*, II(8.4), pp. 156–157).
-/

@[expose] public section

noncomputable section

open Set OnePoint Module MulAction

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

/-- The restriction of an embedding of a `G`-set to a `G`-set which is mapped to it injectively. -/
def SeparatedPoints.comap {G S T V : Type*} [Group G] [MulAction G S] [MulAction G T]
    [NormedAddCommGroup V] [DistribMulAction G V] (a : SeparatedPoints G S V) (i : T → S)
    (hi : Function.Injective i) (hG : ∀ (g : G) t, i (g • t) = g • i t) :
    SeparatedPoints G T V where
  point t := a.point (i t)
  radius := a.radius
  point_smul g t := by rw [hG, a.point_smul]
  norm_point_le t := a.norm_point_le _
  radius_pos := a.radius_pos
  radius_le := a.radius_le
  separated s t h := a.separated _ _ fun h' ↦ h (hi h')
  norm_smul := a.norm_smul

variable (G : Type) [Group G]

/-- The disjoint union of all homogeneous spaces of `G`. -/
abbrev AllOrbits : Type := Σ H : Subgroup G, G ⧸ H

/-- The representation `ℂ ⊕ ℂ^{S₀}`, where `S₀` is the disjoint union of all homogeneous spaces. -/
abbrev AllOrbitsRep : Type := TrivialLine G × SetRep (AllOrbits G)

variable [Finite G]

instance continuousConstSMul_allOrbitsRep : ContinuousConstSMul G (AllOrbitsRep G) :=
  ⟨fun g ↦ (DistribSMul.toLinearMap ℝ (AllOrbitsRep G) g).continuous_of_finiteDimensional⟩

/-- The embedding of the disjoint union of all homogeneous spaces in `AllOrbitsRep G`. -/
def orbitPoints : SeparatedPoints G (AllOrbits G) (AllOrbitsRep G) :=
  (setPoints G (AllOrbits G)).inr fun _ _ ↦ rfl

/-- The dimension of the fixed point set of `H` in `AllOrbitsRep G`. -/
def allOrbitsDim (H : Subgroup G) : ℕ := finrank ℝ (repFixed (AllOrbitsRep G) H)

variable {G}

theorem two_le_allOrbitsDim (H : Subgroup G) : 2 ≤ allOrbitsDim G H := two_le_finrank_line H

/-- Each subgroup is the isotropy group of a point of `AllOrbitsRep G`. -/
theorem exists_stabilizer_allOrbitsRep (H : Subgroup G) :
    ∃ v : AllOrbitsRep G, stabilizer G v = H := by
  refine ⟨(orbitPoints G).point ⟨H, (1 : G)⟩, ?_⟩
  ext g
  have h1 : g • (orbitPoints G).point ⟨H, (1 : G)⟩ = (orbitPoints G).point ⟨H, (g : G)⟩ := by
    rw [← (orbitPoints G).point_smul]
    refine congrArg (fun x : G ⧸ H ↦ (orbitPoints G).point ⟨H, x⟩) ?_
    exact congrArg (QuotientGroup.mk : G → G ⧸ H) (mul_one g)
  rw [mem_stabilizer_iff, h1]
  have hinj : Function.Injective (orbitPoints G).point := fun s t h ↦ by
    by_contra hne
    have h2 := (orbitPoints G).separated s t hne
    rw [h, sub_self, norm_zero] at h2
    linarith [(orbitPoints G).radius_pos]
  rw [hinj.eq_iff, Sigma.mk.injEq]
  constructor
  · rintro ⟨-, h⟩
    have h2 := QuotientGroup.eq.1 (eq_of_heq h)
    rw [mul_one] at h2
    exact H.inv_mem_iff.1 h2
  · intro h
    refine ⟨rfl, heq_of_eq (QuotientGroup.eq.2 ?_)⟩
    rw [mul_one]
    exact H.inv_mem h

/-- The dimensions of the fixed point sets are strictly decreasing. -/
theorem allOrbitsDim_strictAnti : StrictAnti (allOrbitsDim G) := by
  intro H K hHK
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ ?_)
  · exact fun v hv g hg ↦ hv g (hHK.le hg)
  · intro h
    obtain ⟨v, hv⟩ := exists_stabilizer_allOrbitsRep H
    have h1 : v ∈ repFixed (AllOrbitsRep G) H := fun g hg ↦ by
      rw [← hv] at hg
      exact hg
    rw [← h] at h1
    refine hHK.not_ge fun g hg ↦ ?_
    rw [← hv]
    exact h1 g hg

/-- **The Burnside ring acts on the sphere of `AllOrbitsRep G`**: each element is realized by a
pointed self-map with the given marks as degrees. -/
theorem exists_sphereFixedDegree_eq_mark (a : BurnsideRing G) :
    ∃ f : SphereSelfMap G (AllOrbitsRep G), ∀ H, sphereFixedDegree f H = BurnsideRing.mark H a := by
  let R : AddSubgroup (BurnsideRing G) :=
    { carrier := {a | ∃ c : RepClasses (smul_infty_sphereZero G) (smul_infty_sphereZero G)
        (AllOrbitsRep G), ∀ H,
          sphereFixedDegreeHom (SetRep (AllOrbits G)) H c = BurnsideRing.mark H a}
      zero_mem' := ⟨0, fun H ↦ by rw [map_zero, map_zero]⟩
      add_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        exact ⟨c + d, fun H ↦ by rw [map_add, map_add, hc, hd]⟩
      neg_mem' := by
        rintro a ⟨c, hc⟩
        exact ⟨-c, fun H ↦ by rw [map_neg, map_neg, hc]⟩ }
  have hR : ∀ K : Subgroup G, BurnsideRing.classOf (G ⧸ K) ∈ R := fun K ↦ by
    let b : SeparatedPoints G (G ⧸ K) (AllOrbitsRep G) := (orbitPoints G).comap (fun x ↦ ⟨K, x⟩)
      (fun x y h ↦ eq_of_heq (Sigma.mk.inj h).2) fun _ _ ↦ rfl
    refine ⟨smashZeroClass b.indexMap, fun H ↦ ?_⟩
    rw [sphereFixedDegreeHom_smashZeroClass, BurnsideRing.mark_classOf]
    exact b.sphereFixedDegree_indexMap (two_le_finrank_line H)
  have ha : a ∈ Submodule.span ℤ (range (BurnsideRing.basis (G := G))) := by
    rw [BurnsideRing.basis.span_eq]
    trivial
  have ha' : a ∈ R := by
    refine (Submodule.span_le (p := AddSubgroup.toIntSubmodule R)).2 ?_ ha
    rintro _ ⟨o, rfl⟩
    induction o using OrbitType.ind with | h K => ?_
    rw [BurnsideRing.basis_apply_mk]
    exact hR K
  obtain ⟨c, hc⟩ := ha'
  obtain ⟨f, rfl⟩ := exists_smashZeroClass_eq c
  exact ⟨f, fun H ↦ (sphereFixedDegreeHom_smashZeroClass H f).symm.trans (hc H)⟩

end TopComb
