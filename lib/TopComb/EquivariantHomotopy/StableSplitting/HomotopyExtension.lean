module

public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import TopComb.GCW.Cylinder
public import TopComb.GCW.FixedPoints
public import TopComb.GCW.FreeExtension
public import TopComb.GCW.RelSubcomplex
public import TopComb.TransformationGroups.SmashProduct

/-!
# Homotopies which are given on the points with large isotropy groups

Let `G` be a finite group, `(E, e₀)` a pointed `G`-complex and `𝔉` a set of subgroups which is
closed under conjugation and under passing to subgroups. Let `Q` be a `G`-space for which `Q^K` is
contractible for all `K ∈ 𝔉`. Then two pointed `G`-maps `f, f' : E → Q` are homotopic if their
restrictions to the closed subspace of the points `e` with `G_e ∉ 𝔉` are homotopic
(`TopComb.homotopic_of_isotropyIn`): the homotopy is extended over the cells of the types `G/K`,
`K ∈ 𝔉`, of the cylinder on `E`.

This is used for adjacent families of subgroups, see T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, Section II.7.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

universe u v

variable {G : Type v} [Group G]

/-- For a contractible space `Y^L` the map `Y^L → pt` has the disk lifting property. -/
theorem hasDiskLifting_of_contractible {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    (L : Subgroup G) [ContractibleSpace (MulAction.fixedPoints L Y)] (q : ℕ) :
    HasDiskLifting (fixedRestrict (G := G) (ContinuousMap.const Y ()) (fun _ _ ↦ rfl) univ L)
      q := by
  have h2 : MulAction.fixedPoints L Unit = univ := eq_univ_of_forall fun _ _ ↦
    Subsingleton.elim _ _
  let e₁ : ↥(univ ∩ MulAction.fixedPoints L Y) ≃ₜ MulAction.fixedPoints L Y :=
    Homeomorph.setCongr (univ_inter _)
  let e₂ : Unit ≃ₜ ↥(MulAction.fixedPoints L Unit) :=
    (Homeomorph.Set.univ Unit).symm.trans (Homeomorph.setCongr h2.symm)
  have hY : ∀ k < q, ∀ y : MulAction.fixedPoints L Y,
      Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints L Y) y) := fun k _ y ↦ by
    have := HomotopyGroup.subsingleton_of_subsingleton (N := Fin k)
      ((ContractibleSpace.hequiv (MulAction.fixedPoints L Y) Unit).some.toFun y)
    exact (HomotopyGroup.equivOfHomotopyEquiv (N := Fin k)
      (ContractibleSpace.hequiv (MulAction.fixedPoints L Y) Unit).some y).injective.subsingleton
  have : Nonempty (MulAction.fixedPoints L Y) :=
    ⟨(ContractibleSpace.hequiv (MulAction.fixedPoints L Y) Unit).some.invFun ()⟩
  have h := (hasDiskLifting_const_unit hY le_rfl).homeomorph_comp e₁ e₂
  convert h using 1
  ext y

variable [Finite G] [TopologicalSpace G] {E : Type u} [TopologicalSpace E] [T2Space E]
  [MulAction G E] [ContinuousSMul G E]

/-- For a set `𝔊` of subgroups of a finite group which contains with a group all larger groups, the
points with isotropy group in `𝔊` form a closed subspace. -/
theorem isClosed_isotropyIn_of_finite {𝔊 : Set (Subgroup G)}
    (h𝔊 : ∀ H ∈ 𝔊, ∀ H', H ≤ H' → H' ∈ 𝔊) :
    IsClosed (RelGCWComplex.isotropyIn (X := E) 𝔊) := by
  have h : RelGCWComplex.isotropyIn (X := E) 𝔊 = ⋃ H ∈ 𝔊, MulAction.fixedPoints H E := by
    ext x
    rw [mem_iUnion₂]
    exact ⟨fun hx ↦ ⟨_, hx, fun g ↦ g.2⟩, fun ⟨H, hH, hx⟩ ↦ h𝔊 H hH _ fun g hg ↦ hx ⟨g, hg⟩⟩
  rw [h]
  exact (toFinite 𝔊).isClosed_biUnion fun H _ ↦ isClosed_fixedPoints_of_subgroup H

/-- **Extension of a homotopy.** Let `𝔉` be closed under conjugation and under passing to subgroups,
and let `Q^K` be contractible for `K ∈ 𝔉`. Two pointed `G`-maps `f, f' : E → Q` on a pointed
`G`-complex are homotopic if there is a homotopy `m` between them on the subspace of the points with
isotropy group not in `𝔉`. -/
theorem homotopic_of_isotropyIn {e₀ : E} (K : RelGCWComplex G (univ : Set E) {e₀}) {Q : Type*}
    [TopologicalSpace Q] [MulAction G Q] [ContinuousSMul G Q] {q₀ : Q}
    (hq₀ : ∀ g : G, g • q₀ = q₀) (he₀ : ∀ g : G, g • e₀ = e₀) {𝔉 : Set (Subgroup G)}
    (hconj : ∀ H, ∀ g : G, H.map (MulAut.conj g).toMonoidHom ∈ 𝔉 → H ∈ 𝔉)
    (hsub : ∀ H ∈ 𝔉, ∀ H', H' ≤ H → H' ∈ 𝔉)
    (hQ : ∀ H ∈ 𝔉, ContractibleSpace (MulAction.fixedPoints H Q))
    (f f' : PointedEquivariantMap G E Q e₀ q₀) (m : I × E → Q)
    (hm : ContinuousOn m {p | MulAction.stabilizer G p.2 ∉ 𝔉})
    (hmG : ∀ t (g : G) e, MulAction.stabilizer G e ∉ 𝔉 → m (t, g • e) = g • m (t, e))
    (h0 : ∀ e, MulAction.stabilizer G e ∉ 𝔉 → m (0, e) = f.1 e)
    (h1 : ∀ e, MulAction.stabilizer G e ∉ 𝔉 → m (1, e) = f'.1 e)
    (hme : MulAction.stabilizer G e₀ ∉ 𝔉 → ∀ t, m (t, e₀) = q₀) :
    PointedEquivariantHomotopic f f' := by
  classical
  let 𝔊 : Set (Subgroup G) := 𝔉ᶜ
  have h𝔊 : ∀ H ∈ 𝔊, ∀ H', H ≤ H' → H' ∈ 𝔊 := fun H hH H' h hH' ↦ hH (hsub H' hH' H h)
  have hstab : ∀ (g : G) (e : E), MulAction.stabilizer G e ∉ 𝔉 →
      MulAction.stabilizer G (g • e) ∉ 𝔉 := fun g e he h ↦ he
    (hconj _ g (by rwa [← MulAction.stabilizer_smul_eq_stabilizer_map_conj]))
  have : T2Space (GCyl E) := inferInstanceAs (T2Space (I × E))
  let B : Set (GCyl E) := RelGCWComplex.cylBase (C := (univ : Set E)) (D := {e₀})
  have hB : IsClosed B := K.cylinder.isClosed_base
  have hC : IsClosed (RelGCWComplex.isotropyIn (X := GCyl E) 𝔊) := isClosed_isotropyIn_of_finite h𝔊
  have hsC : K.cylinder.IsSubcomplex (univ ∩ RelGCWComplex.isotropyIn 𝔊)
      (B ∩ RelGCWComplex.isotropyIn 𝔊) := RelGCWComplex.isSubcomplex_isotropyIn K.cylinder
    (fun H hH g h ↦ hH (hconj H g h)) h𝔊 (hB.inter hC)
  have hsE : K.cylinder.IsSubcomplex (B ∪ RelGCWComplex.isotropyIn 𝔊) B := by
    have h := RelGCWComplex.IsSubcomplex.iUnion (K := K.cylinder) (ι := Bool)
      (E := fun b ↦ cond b B (univ ∩ RelGCWComplex.isotropyIn 𝔊))
      (E₀ := fun b ↦ cond b B (B ∩ RelGCWComplex.isotropyIn 𝔊))
      (by rintro (_ | _); exacts [hsC, K.cylinder.isSubcomplex_base])
      (by
        rw [← union_eq_iUnion]
        exact hB.union (hB.inter hC))
    rwa [← union_eq_iUnion, ← union_eq_iUnion, univ_inter,
      union_eq_self_of_subset_right inter_subset_left] at h
  let κ : GCyl E → Q := fun p ↦ if p.1 = 0 then f.1 p.2 else if p.1 = 1 then f'.1 p.2 else
    if p.2 = e₀ then q₀ else m p
  have k0 : ∀ e, κ (0, e) = f.1 e := fun e ↦ ite_eq_left rfl
  have k1 : ∀ e, κ (1, e) = f'.1 e := fun e ↦ (ite_eq_right one_ne_zero).trans (ite_eq_left rfl)
  have ke : ∀ t, κ (t, e₀) = q₀ := fun t ↦ by
    change (if t = 0 then f.1 e₀ else if t = 1 then f'.1 e₀ else if e₀ = e₀ then q₀ else _) = q₀
    rw [f.2, f'.2, ite_eq_left rfl, ite_self, ite_self]
  have km : ∀ t e, MulAction.stabilizer G e ∉ 𝔉 → κ (t, e) = m (t, e) := fun t e he ↦ by
    change (if t = 0 then f.1 e else if t = 1 then f'.1 e else if e = e₀ then q₀ else m (t, e)) = _
    split_ifs with a b c
    · rw [a, h0 e he]
    · rw [b, h1 e he]
    · subst c
      exact (hme he t).symm
    · rfl
  have hB' : ∀ p : GCyl E, p ∈ B ↔ (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = e₀ := fun p ↦
    or_congr (and_iff_left (mem_univ _)) Iff.rfl
  have hκ : ContinuousOn κ (B ∪ RelGCWComplex.isotropyIn 𝔊) := by
    have c0 : IsClosed {p : GCyl E | p.1 = 0} := isClosed_singleton.preimage continuous_fst
    have c1 : IsClosed {p : GCyl E | p.1 = 1} := isClosed_singleton.preimage continuous_fst
    have ce : IsClosed {p : GCyl E | p.2 = e₀} := isClosed_singleton.preimage continuous_snd
    have h2 : B = ({p : GCyl E | p.1 = 0} ∪ {p | p.1 = 1}) ∪ {p | p.2 = e₀} := Set.ext hB'
    have d0 : ContinuousOn κ {p : GCyl E | p.1 = 0} :=
      (f.1.continuous.comp continuous_snd).continuousOn.congr fun p hp ↦
        (congrArg (fun t ↦ κ (t, p.2)) hp).trans (k0 p.2)
    have d1 : ContinuousOn κ {p : GCyl E | p.1 = 1} :=
      (f'.1.continuous.comp continuous_snd).continuousOn.congr fun p hp ↦
        (congrArg (fun t ↦ κ (t, p.2)) hp).trans (k1 p.2)
    have de : ContinuousOn κ {p : GCyl E | p.2 = e₀} :=
      continuousOn_const.congr fun p hp ↦ (congrArg (fun e ↦ κ (p.1, e)) hp).trans (ke p.1)
    have hle : ∀ p ∈ RelGCWComplex.isotropyIn (X := GCyl E) 𝔊,
        MulAction.stabilizer G p.2 ∉ 𝔉 := fun p hp h ↦
      hp ((GCyl.stabilizer_eq (G := G) p).symm ▸ h)
    have dm : ContinuousOn κ (RelGCWComplex.isotropyIn (X := GCyl E) 𝔊) :=
      ContinuousOn.congr (hm.mono hle) fun p hp ↦ km p.1 p.2 (hle p hp)
    rw [h2]
    exact ((d0.union_of_isClosed d1 c0 c1).union_of_isClosed de (c0.union c1) ce).union_of_isClosed
      dm ((c0.union c1).union ce) hC
  have hκG : ∀ (g : G), ∀ p ∈ B ∪ RelGCWComplex.isotropyIn 𝔊, κ (g • p) = g • κ p := by
    rintro g ⟨t, e⟩ (hp | hp)
    · rcases (hB' _).1 hp with (rfl | rfl) | rfl
      · exact (k0 _).trans ((f.1.map_smul g e).trans (congrArg (g • ·) (k0 e).symm))
      · exact (k1 _).trans ((f'.1.map_smul g e).trans (congrArg (g • ·) (k1 e).symm))
      · refine (congrArg (fun e ↦ κ (t, e)) (he₀ g)).trans ?_
        rw [ke, hq₀]
    · replace hp : MulAction.stabilizer G e ∉ 𝔉 :=
        fun h ↦ hp ((GCyl.stabilizer_eq (G := G) ((t, e) : GCyl E)).symm ▸ h)
      exact (km t _ (hstab g e hp)).trans ((hmG t g e hp).trans (congrArg (g • ·) (km t e hp).symm))
  obtain ⟨-, L, -, -, -, hLc, hLG, hLD, -, -⟩ := hsE.rel.exists_extend_lift
    (ContinuousMap.const Q ()) (fun _ _ ↦ rfl) (S := fun _ ↦ univ) (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ mem_univ _) (fun n j ↦ by
      have h2 := hsE.rel.charMap_center_mem n j
      have h3 : hsE.rel.isotropy n j ∈ 𝔉 := by
        rw [← RelGCWComplex.stabilizer_charMap_center]
        by_contra h4
        exact h2.2 (hsE.rel.base_subset_skeletonLT n (.inr h4))
      have := hQ _ h3
      exact hasDiskLifting_of_contractible _ n)
    (fun _ ↦ ()) continuousOn_const (fun _ _ _ _ ↦ rfl) κ hκ hκG (fun _ _ ↦ mem_univ _)
    fun _ _ ↦ rfl
  refine ⟨{
    toFun := fun p ↦ L p
    continuous_toFun := ?_
    map_zero_left := fun e ↦ (hLD _ (.inl ((hB' _).2 (.inl (.inl rfl))))).trans (k0 e)
    map_one_left := fun e ↦ (hLD _ (.inl ((hB' _).2 (.inl (.inr rfl))))).trans (k1 e)
    prop' := fun t g e ↦ hLG g ((t, e) : GCyl E) (mem_univ _) },
    fun t ↦ (hLD _ (.inl ((hB' _).2 (.inr rfl)))).trans (ke t)⟩
  exact continuousOn_univ.1 (hLc.mono fun _ _ ↦ mem_univ _)

end TopComb
