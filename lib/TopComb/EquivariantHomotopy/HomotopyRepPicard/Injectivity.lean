module

public import TopComb.EquivariantHomotopy.HomotopyRepPicard.DegreeInvariant

/-!
# The degree homomorphism is injective

For a finite group `G`, the homomorphism `D : v^∞(G) → Pic(G)` given by the degree functions modulo
the Burnside ring is injective (T. tom Dieck, *Transformation Groups*, pp. 175–176).

Let `D([X] - [Y]) = 1`. After joining with the unit sphere of a large representation and composing
with a self-map which realizes an element of the Burnside ring, there is a `G`-map `u : X → Y` whose
degrees are congruent to signs `ε(H)` modulo `o(G)`. The equivariant Hopf theorem then allows one to
change the degrees by multiples of `o(G)`, and a map with the degrees `ε(H)` is a `G`-homotopy
equivalence.

* `TopComb.HomotopyRep.exists_degreeFunction_eq_of_modEq`: the change of the degrees;
* `TopComb.HomotopyRep.gHomotopyEquivalent_of_modEq`: the homotopy equivalence;
* `TopComb.HomotopyRep.degreeInvariant_injective`: the theorem.
-/

@[expose] public section

noncomputable section

open Set MulAction

namespace TopComb.HomotopyRep

open HomotopySphere ConeCohomology

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] {X Y : Type}
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ}

/-- **Maps are determined by their degrees**: two `G`-maps from a stable homotopy representation
with the same degree functions are `G`-homotopic. -/
theorem isGHomotopic_of_degreeFunction_eq (hX : IsStable X d) (hY : Geometric Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) {f₀ f₁ : GMap G X Y}
    (hf : ∀ H, degreeFunction oX oY f₀ H = degreeFunction oX oY f₁ H) :
    IsGHomotopic G f₀.1 f₁.1 := by
  have := hX.continuous
  have := hY.continuous
  have := hX.toGeneralized.t2Space
  obtain ⟨K, -⟩ := hX.bounded
  obtain ⟨O, hO⟩ := exists_hopfOrientation hX.toGeometric hY oX oY
  have hpos (L : Subgroup G) : 0 < d L - 1 := by have := hX.three_le L; omega
  have hdim (L : Subgroup G) (_ : L ∈ hopfSupport X Y fun H => d H - 1) :
      0 < d L - 1 ∧ fixedAbove L X ⊆ K.skeletonLT (d L - 1 - 1) := by
    refine ⟨hpos L, ?_⟩
    rintro x ⟨hx, hne⟩
    have h2 := hX.drop L (stabilizer G x)
      (lt_of_le_of_ne (fun g hg => hx ⟨g, hg⟩) (Ne.symm hne))
    exact K.skeletonLT_mono (by omega) (hX.fixedPoints_subset K (stabilizer G x) fun g => g.2)
  refine ((hopfAssumptions hX.toGeometric hY K).isGHomotopic_iff O hdim
    (fun L _ => by have := hX.three_le L; omega) f₀ f₁).mpr fun L hL => ?_
  rw [hO, hO]
  exact hf L

/-- **Changing degrees by multiples of `o(G)`**: if the degrees of `u : X → Y` are congruent to
signs `ε(H)` modulo `o(G)`, there is a `G`-map with the degrees `ε(H)`. -/
theorem exists_degreeFunction_eq_of_modEq (hX : IsStable X d) (hY : Geometric Y d)
    {oX : RepOrientation X d} {oY : RepOrientation Y d}
    (ho : letI := hX.continuous; letI := hY.continuous; Coherent oX oY) (u : GMap G X Y)
    (ε : OrbitType G → ℤˣ)
    (hu : ∀ H, degreeFunction oX oY u H ≡ ε (OrbitType.mk H) [ZMOD weylLcm G]) :
    ∃ v : GMap G X Y, ∀ H, degreeFunction oX oY v H = ε (OrbitType.mk H) := by
  have := hX.continuous
  have := hY.continuous
  have hs (H : Subgroup G) : HasIndex (fixedPoints H X) (d H) := hX.spheres H (isClosed_discrete _)
  have hcop (H : Subgroup G) : IsCoprime (degreeFunction oX oY u H) (weylLcm G : ℤ) := by
    obtain ⟨k, hk⟩ := (hu H).dvd
    refine ⟨ε (OrbitType.mk H), ε (OrbitType.mk H) * k, ?_⟩
    have h1 : ((ε (OrbitType.mk H) : ℤˣ) : ℤ) * ε (OrbitType.mk H) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    linear_combination h1 - (ε (OrbitType.mk H) : ℤ) * hk
  obtain ⟨w, hw⟩ := exists_inverse_modEq hX.toGeometric hY oX oY (weylLcm_ne_zero G) u hcop
  have ho' : Coherent oY oX := fun g H K hK n hH hK' => (ho g H K hK n hH hK').symm
  obtain ⟨c, -, hc⟩ := HasDegrees.of_coherent hY hX.toGeometric ho' w
  obtain ⟨a₂, ha₂⟩ := exists_mark_eq_selfDegree hX.toGeometric (w.comp u)
  -- the product of the degrees of `w` with the signs lies in the Burnside ring
  obtain ⟨a₃, ha₃⟩ : ∃ a : BurnsideRing G, ∀ H, BurnsideRing.mark H a =
      degreeFunction oY oX w H * ε (OrbitType.mk H) := by
    have h1 : (fun o => c o * ε o) ∈ (BurnsideRing.ghostHom (G := G)).range := by
      refine mk_mem_burnsideSubring_iff.mp ?_
      rw [show DegreeRing.mk G (fun o => c o * ε o) =
        DegreeRing.mk G (BurnsideRing.ghostHom a₂) from mk_eq_mk_iff.mpr fun o => ?_]
      · exact mk_mem_burnsideSubring_iff.mpr ⟨a₂, rfl⟩
      · rw [← OrbitType.mk_out o, BurnsideRing.ghostHom_apply_mk, ha₂, ← degreeFunction_self hs oX,
          degreeFunction_comp oX oY oX, hc]
        exact ((hu _).mul_left _).symm
    obtain ⟨a, ha⟩ := h1
    refine ⟨a, fun H => ?_⟩
    rw [← BurnsideRing.ghostHom_apply_mk, ha, ← hc]
  suffices h : ∃ v : GMap G X Y, ∀ H ∈ (univ : Set (Subgroup G)),
      degreeFunction oX oY v H = ε (OrbitType.mk H) from h.imp fun v hv H => hv H trivial
  refine closedFamily_induction (P := fun 𝔉 => ∃ v : GMap G X Y, ∀ H ∈ 𝔉,
    degreeFunction oX oY v H = ε (OrbitType.mk H)) ⟨u, fun _ h => h.elim⟩ ?_
  rintro 𝔉 K h𝔉 hK hK' ⟨v, hv⟩
  obtain ⟨a₁, ha₁⟩ := exists_mark_eq_selfDegree hX.toGeometric (w.comp v)
  have hmark (H : Subgroup G) : BurnsideRing.mark H (a₁ - a₃) =
      degreeFunction oY oX w H * (degreeFunction oX oY v H - ε (OrbitType.mk H)) := by
    rw [map_sub, ha₁, ha₃, ← degreeFunction_self hs oX, degreeFunction_comp oX oY oX, mul_sub]
  have h1 := dvd_mark_of_family h𝔉 hK' (a := a₁ - a₃) fun L hL => by
    rw [hmark, hv L hL, sub_self, mul_zero]
  rw [hmark] at h1
  have h2 : IsCoprime (Nat.card (NormalizerQuotient K) : ℤ) (degreeFunction oY oX w K) := by
    obtain ⟨k, hk⟩ := (hw K).dvd
    have h3 : IsCoprime (weylLcm G : ℤ) (degreeFunction oY oX w K) :=
      ⟨k, degreeFunction oX oY u K, by linear_combination -hk⟩
    exact h3.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr (card_dvd_weylLcm K))
  have h3 := (Int.modEq_iff_dvd.mpr (h2.dvd_of_dvd_mul_left h1))
  obtain ⟨v', hv', hagree⟩ := exists_degreeFunction_eq_of_family hX.toGeometric hY oX oY
    (hX.isotropy K) (hX.three_le K) (fun L hL => by have := hX.drop K L hL; omega) h𝔉 hK hK' v h3
  refine ⟨v', ?_⟩
  rintro L (hL | ⟨g, rfl⟩)
  · rw [degreeFunction_eq_of_forall_isotropyIn oX oY h𝔉 hagree hL, hv L hL]
  · have h4 : OrbitType.mk (mapConjSubgroup g K) = OrbitType.mk K :=
      OrbitType.mk_eq_mk_iff.mpr (Subgroup.isConjugate_symm (Subgroup.isConjugate_iff.mpr ⟨g, rfl⟩))
    rw [degreeFunction_conj ho v' g rfl (hX.dim_mapConjSubgroup g K), hv', h4]

/-- **A criterion for equivariant homotopy equivalence**: stable homotopy representations `X` and
`Y` with the same dimension function have the same `G`-homotopy type if there is a `G`-map `X → Y`
with degrees congruent to signs modulo `o(G)`. -/
theorem gHomotopyEquivalent_of_modEq (hX : IsStable X d) (hY : IsStable Y d)
    {oX : RepOrientation X d} {oY : RepOrientation Y d}
    (ho : letI := hX.continuous; letI := hY.continuous; Coherent oX oY) (u : GMap G X Y)
    (ε : OrbitType G → ℤˣ)
    (hu : ∀ H, degreeFunction oX oY u H ≡ ε (OrbitType.mk H) [ZMOD weylLcm G]) :
    GHomotopyEquivalent G X Y := by
  have := hX.continuous
  have := hY.continuous
  have hsq (o : OrbitType G) : ((ε o : ℤˣ) : ℤ) * ε o = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  obtain ⟨v, hv⟩ := exists_degreeFunction_eq_of_modEq hX hY.toGeometric ho u ε hu
  obtain ⟨w, hw⟩ := exists_inverse_modEq hX.toGeometric hY.toGeometric oX oY (weylLcm_ne_zero G) v
    fun H => by
      rw [hv]
      exact isCoprime_of_isUnit (ε _).isUnit
  have ho' : Coherent oY oX := fun g H K hK n hH hK' => (ho g H K hK n hH hK').symm
  obtain ⟨w', hw'⟩ := exists_degreeFunction_eq_of_modEq hY hX.toGeometric ho' w ε fun H => by
    have h1 := (hw H).mul_left (ε (OrbitType.mk H))
    rwa [hv, ← mul_assoc, hsq, one_mul, mul_one] at h1
  refine ⟨v, w', ?_, ?_⟩
  · refine isGHomotopic_of_degreeFunction_eq hX hX.toGeometric oX oX (f₀ := w'.comp v)
      (f₁ := GMap.id) fun H => ?_
    rw [degreeFunction_comp oX oY oX, hv, hw', hsq, degreeFunction_id]
  · refine isGHomotopic_of_degreeFunction_eq hY hY.toGeometric oY oY (f₀ := v.comp w')
      (f₁ := GMap.id) fun H => ?_
    rw [degreeFunction_comp oY oX oY, hv, hw', hsq, degreeFunction_id]

variable (G) in
/-- **The degree homomorphism `D : v^∞(G) → Pic(G)` is injective** (pp. 175–176). -/
theorem degreeInvariant_injective : Function.Injective (degreeInvariant G) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨x, hx⟩ h0
  refine Subtype.ext ?_
  change x = 0
  obtain ⟨X, Y, d, d', hX, hY, rfl⟩ := exists_eq_repClass_sub x
  obtain rfl := dim_eq_of_mem_ker hX hY hx
  obtain ⟨f, c, hf, hc⟩ := exists_hasDegrees_isCoprime hX.toGeometric hY.toGeometric
  have h1 : picardClass c hc = picardClass (1 : OrbitType G → ℤ) fun _ => isCoprime_one_left := by
    rw [← degreeInvariant_eq hX hY hx hf hc, h0]
    exact (congrArg (QuotientGroup.mk' (signUnits G ⊔ burnsideUnits G)) (Units.ext
      (map_one (DegreeRing.mk G)))).trans (map_one _) |>.symm
  obtain ⟨ε, a, ha⟩ := (picardClass_eq_iff hc _).mp h1
  -- the join with the unit sphere of a large representation
  obtain ⟨V, _, _, _, ρ, hV⟩ := exists_isLarge G
  have hV' := ordinary_repSphere ρ
  obtain ⟨A, hA, hA1, hA2⟩ := exists_repClass_add hX (Y := ⟨RepSphere ρ⟩) hV'
  obtain ⟨B, hB, hB1, hB2⟩ := exists_repClass_add hY (Y := ⟨RepSphere ρ⟩) hV'
  have sA := hV.isStable.join hX.toGeometric hA1 hA.toGeometric
  have sB := hV.isStable.join hY.toGeometric hB1 hB.toGeometric
  obtain ⟨F, hF⟩ := hf.join hX.toGeometric hY.toGeometric hV'.spheres rfl hA.toGeometric
    hB.toGeometric hA1 hB1
  obtain ⟨g, hg⟩ := sA.realize a
  obtain ⟨oA, oB, ho⟩ := exists_coherentOrientations hA.toGeometric hB.toGeometric
  obtain ⟨c', -, hc'⟩ := HasDegrees.of_coherent hA.toGeometric hB.toGeometric ho F
  have hδ (o : OrbitType G) : ∃ δ : ℤˣ, c o * δ = c' o := by
    have h2 := hF oA oB o.out
    rw [← hc', OrbitType.mk_out] at h2
    exact h2
  choose δ hδ using hδ
  have he : GHomotopyEquivalent G A B := by
    refine gHomotopyEquivalent_of_modEq sA sB ho (F.comp g)
      (fun o => δ o * MulEquiv.piUnits ε o) fun H => ?_
    rw [degreeFunction_comp oA oA oB, degreeFunction_self (fun H => hA.spheres H
      (isClosed_discrete _)), hg, ← hc', ← hδ, Units.val_mul]
    have h3 := (ha (OrbitType.mk H)).mul_left (δ (OrbitType.mk H) * MulEquiv.piUnits ε
      (OrbitType.mk H) : ℤ)
    have h4 : ((MulEquiv.piUnits ε (OrbitType.mk H) : ℤˣ) : ℤ) * ε.1 (OrbitType.mk H) = 1 := by
      change ((MulEquiv.piUnits ε (OrbitType.mk H) : ℤˣ) : ℤ) * (MulEquiv.piUnits ε _ : ℤˣ) = 1
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [BurnsideRing.ghostHom_apply_mk] at h3
    change _ * 1 ≡ _ [ZMOD _] at h3
    rw [mul_one] at h3
    refine (h3.trans (congrArg (· % (weylLcm G : ℤ)) ?_)).symm
    linear_combination (δ (OrbitType.mk H) * BurnsideRing.mark H a * c (OrbitType.mk H) : ℤ) * h4
  have h5 : repClass A hA = repClass B hB := congrArg _ (Subtype.ext (GHType.mk_eq_mk.mpr he))
  rw [sub_eq_zero]
  exact add_right_cancel (hA2.trans (h5.trans hB2.symm))

end TopComb.HomotopyRep
