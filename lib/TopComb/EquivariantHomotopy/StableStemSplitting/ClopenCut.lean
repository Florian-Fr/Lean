module

public import TopComb.EquivariantHomotopy.StableTheory.StableExact

/-!
# Decomposition of stable classes along clopen invariant subsets

Let `Y` be a `G`-space and `q : Y → J` a locally constant invariant function to a finite set. For
`j ∈ J` let `e_j : Y⁺ → Y⁺` be the identity on `q⁻¹(j)`, and let it send the other points to the
base point (`TopComb.AddBasepoint.cut`). Then each `z ∈ ω₀ᴳ(X; Y⁺)` is the sum of the classes
`(e_j)_* z` (`TopComb.StableClasses.sum_cutHom_fibre`). This is the additivity of `ω₀ᴳ(X; Y⁺)` for
finite disjoint unions `Y`.

The proof uses the exact sequence of the mapping cone of a map `e_j`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

variable {G : Type*} [Group G] {Y : Type*} [TopologicalSpace Y] [MulAction G Y]

/-! ### The cut maps -/

open Classical in
/-- **The cut map** `Y⁺ → Y⁺` of a clopen invariant subset `T`: the identity on `T`, and the
constant map to the base point on the complement. -/
def AddBasepoint.cut (T : Set Y) (hT : IsClopen T) (hG : ∀ (g : G) y, g • y ∈ T ↔ y ∈ T) :
    PointedEquivariantMap G (AddBasepoint Y) (AddBasepoint Y) (Sum.inr ()) (Sum.inr ()) :=
  ⟨⟨⟨Sum.elim (fun y ↦ if y ∈ T then Sum.inl y else Sum.inr ()) fun _ ↦ Sum.inr (),
      continuous_sum_dom.2 ⟨continuous_if (fun y hy ↦ by
        rw [show {y | y ∈ T} = T from rfl, hT.frontier_eq] at hy
        exact hy.elim) continuous_inl.continuousOn continuous_const.continuousOn,
          continuous_const⟩⟩, fun g t ↦ by
    rcases t with y | y
    · change (if g • y ∈ T then (Sum.inl (g • y) : AddBasepoint Y) else Sum.inr ()) =
        g • (if y ∈ T then (Sum.inl y : AddBasepoint Y) else Sum.inr ())
      by_cases h : y ∈ T
      · rw [ite_eq_left h, ite_eq_left ((hG g y).2 h)]
        rfl
      · rw [ite_eq_right h, ite_eq_right (mt (hG g y).1 h)]
        rfl
    · rfl⟩, rfl⟩

namespace AddBasepoint

variable {T T' : Set Y} (hT : IsClopen T) (hG : ∀ (g : G) y, g • y ∈ T ↔ y ∈ T)
  (hT' : IsClopen T') (hG' : ∀ (g : G) y, g • y ∈ T' ↔ y ∈ T')

/-- The cut map is the identity on `T`. -/
theorem cut_of_mem {y : Y} (h : y ∈ T) : (cut T hT hG).1 (Sum.inl y) = Sum.inl y :=
  ite_eq_left h

/-- The cut map is constant on the complement of `T`. -/
theorem cut_of_notMem {y : Y} (h : y ∉ T) : (cut T hT hG).1 (Sum.inl y) = Sum.inr () :=
  ite_eq_right h

include hG hG' in
omit [TopologicalSpace Y] in
/-- The intersection of invariant subsets is invariant. -/
theorem smul_mem_inter_iff (g : G) (y : Y) : g • y ∈ T ∩ T' ↔ y ∈ T ∩ T' :=
  and_congr (hG g y) (hG' g y)

/-- The composite of two cut maps is the cut map of the intersection. -/
theorem cut_comp_cut : (cut T hT hG).comp (cut T' hT' hG') = cut (T ∩ T') (hT.inter hT')
    (smul_mem_inter_iff hG hG') := by
  refine Subtype.ext (EquivariantMap.ext fun t ↦ ?_)
  rcases t with y | y
  · by_cases h' : y ∈ T'
    · refine (congrArg (cut T hT hG).1 (cut_of_mem hT' hG' h')).trans ?_
      by_cases h : y ∈ T
      · exact (cut_of_mem hT hG h).trans
          (cut_of_mem (hT.inter hT') (smul_mem_inter_iff hG hG') ⟨h, h'⟩).symm
      · exact (cut_of_notMem hT hG h).trans
          (cut_of_notMem (hT.inter hT') (smul_mem_inter_iff hG hG') fun h1 ↦ h h1.1).symm
    · refine (congrArg (cut T hT hG).1 (cut_of_notMem hT' hG' h')).trans ?_
      exact (cut_of_notMem (hT.inter hT') (smul_mem_inter_iff hG hG') fun h1 ↦ h' h1.2).symm
  · rfl

/-- The cut map of the empty set is constant. -/
theorem cut_empty (h : T = ∅) : cut T hT hG = .const (Sum.inr ()) smul_base := by
  subst h
  refine Subtype.ext (EquivariantMap.ext fun t ↦ ?_)
  rcases t with y | y
  · exact cut_of_notMem _ _ (notMem_empty y)
  · rfl

/-- The inclusion of `Y⁺` into the mapping cone of the cut map of `T` is homotopic to its composite
with the cut map of the complement of `T`. -/
theorem incl_comp_cut_compl_homotopic (hc : IsClopen Tᶜ)
    (hGc : ∀ (g : G) y, g • y ∈ Tᶜ ↔ y ∈ Tᶜ) : PointedEquivariantHomotopic
      ((MappingCone.incl smul_base (cut T hT hG)).comp (cut Tᶜ hc hGc))
        (MappingCone.incl smul_base (cut T hT hG)) := by
  classical
  let C := MappingCone smul_base (cut T hT hG)
  let F : I × AddBasepoint Y → C := fun p ↦ Sum.elim (fun y ↦ if y ∈ T then
    MappingCone.cone smul_base (cut T hT hG) (Sum.inl y) p.1 else
      (MappingCone.incl smul_base (cut T hT hG)).1 (Sum.inl y))
        (fun _ ↦ MappingCone.base smul_base (cut T hT hG)) p.2
  have hmem {t : I} {y : Y} (h : y ∈ T) : F (t, Sum.inl y) =
      MappingCone.cone smul_base (cut T hT hG) (Sum.inl y) t := ite_eq_left h
  have hnot {t : I} {y : Y} (h : y ∉ T) : F (t, Sum.inl y) =
      (MappingCone.incl smul_base (cut T hT hG)).1 (Sum.inl y) := ite_eq_right h
  refine ⟨{
    toFun := F
    continuous_toFun := ?_
    map_zero_left := fun t ↦ ?_
    map_one_left := fun t ↦ ?_
    prop' := fun t g x ↦ ?_ }, fun _ ↦ rfl⟩
  · refine (Homeomorph.prodSumDistrib (X := I) (Y := Y) (Z := Unit)).symm.comp_continuous_iff'.1
      (continuous_sum_dom.2 ⟨?_, continuous_const⟩)
    have h1 : IsClopen {p : I × Y | p.2 ∈ T} := hT.preimage continuous_snd
    refine continuous_if (fun p hp ↦ ?_) ?_ ?_
    · rw [h1.frontier_eq] at hp
      exact hp.elim
    · exact ((MappingCone.continuous_cone _ _).comp
        ((continuous_inl.comp continuous_snd).prodMk continuous_fst)).continuousOn
    · exact ((MappingCone.incl smul_base (cut T hT hG)).1.continuous.comp
        (continuous_inl.comp continuous_snd)).continuousOn
  · rcases t with y | y
    · by_cases h : y ∈ T
      · refine (hmem h).trans ((MappingCone.cone_zero _ _ _).trans ?_)
        exact (congrArg (MappingCone.incl smul_base (cut T hT hG)).1
          (cut_of_notMem hc hGc fun h' : y ∈ Tᶜ ↦ h' h)).symm
      · refine (hnot h).trans ?_
        exact (congrArg (MappingCone.incl smul_base (cut T hT hG)).1
          (cut_of_mem hc hGc (show y ∈ Tᶜ from h))).symm
    · rfl
  · rcases t with y | y
    · by_cases h : y ∈ T
      · refine (hmem h).trans ((MappingCone.cone_one _ _ _).trans ?_)
        exact congrArg (MappingCone.incl smul_base (cut T hT hG)).1 (cut_of_mem hT hG h)
      · exact hnot h
    · rfl
  · rcases x with y | y
    · by_cases h : y ∈ T
      · refine (hmem ((hG g y).2 h)).trans ?_
        exact (congrArg (g • ·) (hmem h)).symm
      · refine (hnot (mt (hG g y).1 h)).trans ?_
        exact ((MappingCone.incl smul_base (cut T hT hG)).1.map_smul g (Sum.inl y)).trans
          (congrArg (g • ·) (hnot h)).symm
    · exact (MappingCone.smul_base _ _ g).symm

end AddBasepoint

/-! ### The decomposition of stable classes -/

namespace StableClasses

variable {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀}
  {T T' : Set Y} (hT : IsClopen T) (hG : ∀ (g : G) y, g • y ∈ T ↔ y ∈ T)
  (hT' : IsClopen T') (hG' : ∀ (g : G) y, g • y ∈ T' ↔ y ∈ T')

/-- The endomorphism `(e_T)_*` of `ω₀ᴳ(X; Y⁺)` of a clopen invariant subset `T` of `Y`. -/
def cutHom : StableClasses hx₀ (AddBasepoint.smul_base (G := G) (Z := Y)) →+
    StableClasses hx₀ (AddBasepoint.smul_base (G := G) (Z := Y)) :=
  mapHom (.id G x₀) (AddBasepoint.cut T hT hG)

/-- The value of `TopComb.StableClasses.cutHom`. -/
theorem cutHom_apply (z : StableClasses hx₀ (AddBasepoint.smul_base (G := G) (Z := Y))) :
    cutHom hT hG z = StableClasses.map (.id G x₀) (AddBasepoint.cut T hT hG) z := rfl

/-- The composite of two endomorphisms `(e_T)_*`. -/
theorem cutHom_cutHom (z : StableClasses hx₀ (AddBasepoint.smul_base (G := G) (Z := Y))) :
    cutHom hT hG (cutHom hT' hG' z) =
      cutHom (hT.inter hT') (AddBasepoint.smul_mem_inter_iff hG hG') z := by
  rw [cutHom_apply, cutHom_apply, map_map, AddBasepoint.cut_comp_cut]
  rfl

/-- The endomorphism of the empty subset is zero. -/
theorem cutHom_empty (h : T = ∅) (z : StableClasses hx₀
    (AddBasepoint.smul_base (G := G) (Z := Y))) : cutHom hT hG z = 0 := by
  rw [cutHom_apply, AddBasepoint.cut_empty hT hG h]
  exact map_const_right _ z

/-- Equal subsets have the same endomorphism. -/
theorem cutHom_congr (h : T = T') (z : StableClasses hx₀
    (AddBasepoint.smul_base (G := G) (Z := Y))) : cutHom hT hG z = cutHom hT' hG' z := by
  subst h
  rfl

/-- An element `w` with `(e_T)_* w = 0` and `(e_{Y - T})_* w = 0` is zero. -/
theorem eq_zero_of_cutHom_eq_zero (hc : IsClopen Tᶜ) (hGc : ∀ (g : G) y, g • y ∈ Tᶜ ↔ y ∈ Tᶜ)
    {w : StableClasses hx₀ (AddBasepoint.smul_base (G := G) (Z := Y))}
    (h1 : cutHom hT hG w = 0) (h2 : cutHom hc hGc w = 0) : w = 0 := by
  let P := MappingCone.incl AddBasepoint.smul_base (AddBasepoint.cut T hT hG)
  have h3 : (mapHom (.id G x₀) P : _ →+ StableClasses hx₀ (MappingCone.smul_base
      AddBasepoint.smul_base (AddBasepoint.cut T hT hG))) w = 0 := by
    have h4 : (StableClasses.map (.id G x₀) P (cutHom hc hGc w) : StableClasses hx₀
        (MappingCone.smul_base AddBasepoint.smul_base (AddBasepoint.cut T hT hG))) =
          StableClasses.map (.id G x₀) P w := by
      rw [cutHom_apply, map_map]
      exact map_congr (.refl _) (AddBasepoint.incl_comp_cut_compl_homotopic hT hG hc hGc) w
    refine h4.symm.trans ?_
    rw [h2]
    exact map_zero (mapHom (.id G x₀) P)
  obtain ⟨v, hv⟩ := (exact_right (AddBasepoint.cut T hT hG) w).1 h3
  have h5 : cutHom hT hG v = w := hv
  rw [← h5, ← h1, ← h5, cutHom_cutHom]
  exact cutHom_congr _ _ _ _ (inter_self T).symm v

/-- **The decomposition along a clopen invariant subset**: `z = (e_T)_* z + (e_{Y - T})_* z`. -/
theorem cutHom_add_cutHom_compl (hc : IsClopen Tᶜ) (hGc : ∀ (g : G) y, g • y ∈ Tᶜ ↔ y ∈ Tᶜ)
    (z : StableClasses hx₀ (AddBasepoint.smul_base (G := G) (Z := Y))) :
    cutHom hT hG z + cutHom hc hGc z = z := by
  refine sub_eq_zero.1 (eq_zero_of_cutHom_eq_zero hT hG hc hGc ?_ ?_)
  · rw [map_sub, _root_.map_add, cutHom_cutHom, cutHom_cutHom,
      cutHom_empty _ _ (inter_compl_self T), add_zero, cutHom_congr _ _ hT hG (inter_self T),
      sub_self]
  · rw [map_sub, _root_.map_add, cutHom_cutHom, cutHom_cutHom,
      cutHom_empty _ _ (compl_inter_self T), zero_add, cutHom_congr _ _ hc hGc (inter_self Tᶜ),
      sub_self]

/-- **The decomposition along two disjoint clopen invariant subsets**:
`(e_{T ∪ T'})_* z = (e_T)_* z + (e_{T'})_* z`. -/
theorem cutHom_union (h : Disjoint T T') (hU : IsClopen (T ∪ T'))
    (hGU : ∀ (g : G) y, g • y ∈ T ∪ T' ↔ y ∈ T ∪ T')
    (z : StableClasses hx₀ (AddBasepoint.smul_base (G := G) (Z := Y))) :
    cutHom hU hGU z = cutHom hT hG z + cutHom hT' hG' z := by
  rw [← cutHom_add_cutHom_compl hT hG hT.compl (fun g y ↦ not_congr (hG g y)) (cutHom hU hGU z),
    cutHom_cutHom, cutHom_cutHom]
  refine congrArg₂ (· + ·) (cutHom_congr _ _ _ _ ?_ z) (cutHom_congr _ _ _ _ ?_ z)
  · exact inter_eq_left.2 subset_union_left
  · ext y
    refine ⟨fun h1 ↦ h1.2.resolve_left h1.1, fun h1 ↦ ⟨fun h2 ↦ disjoint_left.1 h h2 h1, .inr h1⟩⟩

/-- The endomorphism of the whole space is the identity. -/
theorem cutHom_univ (h : T = univ) (z : StableClasses hx₀
    (AddBasepoint.smul_base (G := G) (Z := Y))) : cutHom hT hG z = z := by
  have h1 := cutHom_add_cutHom_compl hT hG hT.compl (fun g y ↦ not_congr (hG g y)) z
  rwa [cutHom_empty (T := Tᶜ) _ _ (by rw [h, compl_univ]), add_zero] at h1

/-- **The decomposition along a locally constant invariant function** `q : Y → J` to a finite set:
each `z ∈ ω₀ᴳ(X; Y⁺)` is the sum of the elements `(e_j)_* z`, where `e_j : Y⁺ → Y⁺` is the identity
on `q⁻¹(j)` and sends the other points to the base point. -/
theorem sum_cutHom_fibre {J : Type*} [Fintype J] {q : Y → J}
    (hq : ∀ j, IsClopen {y | q y = j}) (hqG : ∀ (g : G) y, q (g • y) = q y)
    (z : StableClasses hx₀ (AddBasepoint.smul_base (G := G) (Z := Y))) :
    ∑ j, cutHom (hq j) (fun g y ↦ by rw [mem_ofPred_eq, mem_ofPred_eq, hqG]) z = z := by
  classical
  have hs (s : Finset J) : IsClopen {y | q y ∈ s} := by
    have h1 : {y | q y ∈ s} = ⋃ j ∈ s, {y | q y = j} := by
      ext y
      simp
    rw [h1]
    exact s.finite_toSet.isClopen_biUnion fun j _ ↦ hq j
  have hsG (s : Finset J) (g : G) (y : Y) : g • y ∈ {y | q y ∈ s} ↔ y ∈ {y | q y ∈ s} := by
    rw [mem_ofPred_eq, mem_ofPred_eq, hqG]
  have h1 (s : Finset J) : cutHom (hs s) (hsG s) z =
      ∑ j ∈ s, cutHom (hq j) (fun g y ↦ by rw [mem_ofPred_eq, mem_ofPred_eq, hqG]) z := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact cutHom_empty _ _ (by simp) z
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih]
      have h2 : {y | q y ∈ insert j s} = {y | q y = j} ∪ {y | q y ∈ s} := by
        ext y
        simp
      rw [cutHom_congr (hs _) (hsG _) (h2 ▸ hs _) (h2 ▸ hsG _) h2]
      refine cutHom_union _ _ _ _ (disjoint_left.2 fun y hy hy' ↦ hj ?_) _ _ z
      exact (show q y = j from hy) ▸ hy'
  rw [← h1]
  exact cutHom_univ _ _ (by simp) z

end StableClasses

end TopComb
