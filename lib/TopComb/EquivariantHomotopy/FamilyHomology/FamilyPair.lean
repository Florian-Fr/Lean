module

public import TopComb.EquivariantHomotopy.FamilyHomology.Models
public import TopComb.EquivariantHomotopy.FamilyHomology.Additivity
public import TopComb.TransformationGroups.FamilyJoin.Absorption
public import TauCeti.Topology.ContinuousMap.ApplyProdMk

/-!
# The homology theories `h_*[𝔉₁, 𝔉₂]`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section II.7, p. 150. Let `𝔉₂ ⊆ 𝔉₁` be
families of subgroups of a topological group `G` and `h` an equivariant homology theory.

* `isGCofibration_of_deformation`: a closed `G`-subspace `A = u⁻¹(0)` with a `G`-deformation rel
  `A` which moves `{u < 1}` into `A` is a `G`-cofibration;
* `familyPair 𝔉₁ 𝔉₂`: the pair `(E𝔉₂ * E𝔉₁, E𝔉₂)`; it is a pair of classifying spaces
  `(E𝔉₁, E𝔉₂)` whose inclusion is a closed `G`-cofibration (`isFamilyPair_familyPair`,
  `isGCofibration_familyPair`);
* `GHomologyTheory.familyTheory h 𝔉₁ 𝔉₂`: **the homology theory**
  `h_n[𝔉₁, 𝔉₂](X, A) = h_n((E𝔉₁, E𝔉₂) × (X, A))`; it does not depend on the choice of the pair, up
  to a unique natural isomorphism (`exists_iso_of_isFamilyPair`);
* `GHomologyTheory.projection`: the natural transformation `h_n(E × (X, A)) → h_n(X, A)`; it is an
  isomorphism for `E = E𝔉` if `G ∈ 𝔉` (`GHomologyTheory.isIsoOn_projection`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function unitInterval Topology

namespace TopComb

universe v u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### A criterion for closed `G`-cofibrations -/

/-- Let `A = u⁻¹(0)` for an invariant continuous function `u ≥ 0` on `X`, and let `R_t : X → X` be a
homotopy through `G`-maps, constant on `A`, with `R_0 = id` and `R_1({u < 1}) ⊆ A`. Then `A ⊆ X` is
a closed `G`-cofibration. -/
theorem isGCofibration_of_deformation {X : Type u} [TopologicalSpace X] [MulAction G X]
    {A : SubMulAction G X} (u : C(X, ℝ)) (R : C(I × X, X)) (hu : ∀ (g : G) x, u (g • x) = u x)
    (hu0 : ∀ x, 0 ≤ u x) (hA : ∀ x, x ∈ A ↔ u x = 0)
    (hRG : ∀ t (g : G) x, R (t, g • x) = g • R (t, x)) (hR0 : ∀ x, R (0, x) = x)
    (hRA : ∀ t, ∀ x ∈ A, R (t, x) = x) (hR1 : ∀ x, u x < 1 → R (1, x) ∈ A) :
    IsGCofibration G (A : Set X) := by
  have hAc : IsClosed (A : Set X) := by
    have : (A : Set X) = u ⁻¹' {0} := Set.ext hA
    rw [this]
    exact isClosed_singleton.preimage u.continuous
  refine ⟨hAc, fun g a ha => A.smul_mem g ha, fun Z _ _ _ f φ hf hφ hφG h0 => ?_⟩
  -- below `t = 2 u(x)` run the deformation, above it run `φ` on `R₁(x) ∈ A`
  let s : I × X → I := fun p => projIcc 0 1 zero_le_one ((p.1 : ℝ) / (2 * u p.2))
  let w : I × X → I := fun p => projIcc 0 1 zero_le_one ((p.1 : ℝ) - 2 * u p.2)
  have hwc : Continuous w := continuous_projIcc.comp (by fun_prop)
  have h1 : Continuous fun p : I × X => R (s p, p.2) := by
    refine ContinuousMap.continuous_apply_prodMk_of_fixed R hRA continuous_snd fun p hp => ?_
    have hp : u p.2 ≠ 0 := fun h => hp ((hA _).2 h)
    exact continuous_projIcc.continuousAt.comp (ContinuousAt.div (by fun_prop) (by fun_prop)
      (mul_ne_zero two_ne_zero hp))
  classical
  let Φ : I × X → Z := fun p =>
    if (p.1 : ℝ) ≤ 2 * u p.2 then f (R (s p, p.2)) else φ (w p, R (1, p.2))
  have hmem : ∀ p : I × X, 2 * u p.2 ≤ p.1 → R (1, p.2) ∈ A := fun p hp => by
    refine hR1 _ ?_
    have := p.1.2.2
    linarith
  have hΦA : ∀ t, ∀ a ∈ A, Φ (t, a) = φ (t, a) := fun t a ha => by
    have ha0 := (hA a).1 ha
    by_cases ht : (t : ℝ) ≤ 2 * u a
    · have ht0 : t = 0 := Subtype.ext (le_antisymm (by rw [ha0] at ht; simpa using ht) t.2.1)
      rw [show Φ (t, a) = _ from ite_eq_left ht]
      change f (R (_, a)) = _
      rw [hRA _ a ha, ht0, h0 a ha]
    · rw [show Φ (t, a) = _ from ite_eq_right ht]
      change φ (w (t, a), R (1, a)) = _
      have : w (t, a) = t := by
        change projIcc 0 1 _ ((t : ℝ) - 2 * u a) = t
        rw [ha0, mul_zero, sub_zero]
        exact projIcc_val _ t
      rw [hRA 1 a ha, this]
  refine ⟨⟨Φ, ?_⟩, fun g t x => ?_, fun x => ?_, hΦA⟩
  · refine continuous_if_le (by fun_prop) (by fun_prop)
      (f.continuous.comp h1).continuousOn ?_ fun p hp => ?_
    · refine hφ.comp (hwc.prodMk (by fun_prop)).continuousOn fun p hp => ⟨trivial, hmem p hp⟩
    · have hA1 := hmem p hp.ge
      rw [show w p = 0 from projIcc_of_le_left _ (by rw [hp, sub_self]), h0 _ hA1]
      by_cases hp0 : u p.2 = 0
      · have := (hA _).2 hp0
        change f (R (_, _)) = _
        rw [hRA _ _ this, hRA _ _ this]
      · rw [show s p = 1 from projIcc_of_right_le _ (by
          rw [hp, div_self (mul_ne_zero two_ne_zero hp0)])]
  · change (if (t : ℝ) ≤ 2 * u (g • x) then f (R (s (t, g • x), g • x)) else
      φ (w (t, g • x), R (1, g • x))) = g • (if (t : ℝ) ≤ 2 * u x then f (R (s (t, x), x)) else
      φ (w (t, x), R (1, x)))
    have hs : s (t, g • x) = s (t, x) := by simp only [s, hu]
    have hw : w (t, g • x) = w (t, x) := by simp only [w, hu]
    rw [hu, hs, hw, hRG, hRG]
    split_ifs with h
    · exact hf _ _
    · exact hφG g _ _ (hmem (t, x) (not_le.1 h).le)
  · refine (ite_eq_left (by have := hu0 x; simpa using this)).trans ?_
    rw [show s (0, x) = 0 from projIcc_of_le_left _ (by simp), hR0]

/-! ### The pair `(E𝔉₂ * E𝔉₁, E𝔉₂)` -/

section Join

open MilnorJoinPair

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

variable (G X Y) in
/-- The `G`-subspace `X` of the join `X * Y`: the points `((1 - t) x, t y)` with `t = 0`. -/
def joinLeft : SubMulAction G (MilnorJoinPair X Y) where
  carrier := {z | z.weight true = 0}
  smul_mem' _ _ hz := hz

/-- The function `t ↦ max(0, t - s (1 - t))`, by which `X * Y` is deformed towards `X`. -/
def joinShrink (s t : ℝ) : ℝ :=
  max 0 (t - s * (1 - t))

theorem joinShrink_le_one {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) : joinShrink s t ≤ 1 :=
  max_le zero_le_one (by nlinarith)

theorem pos_of_joinShrink_pos {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) (h : 0 < joinShrink s t) :
    0 < t := by
  rcases lt_max_iff.1 h with h | h
  · exact (lt_irrefl _ h).elim
  · nlinarith

theorem lt_one_of_joinShrink_lt_one {s t : ℝ} (ht : t ≤ 1) (h : 0 < 1 - joinShrink s t) :
    0 < 1 - t := by
  rcases ht.lt_or_eq with h' | rfl
  · linarith
  · simp [joinShrink] at h

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem weight_true_le_one (z : MilnorJoinPair X Y) : z.weight true ≤ 1 := by
  have := z.weight_false
  have := z.nonneg false
  linarith

/-- The deformation `((1 - t) x, t y) ↦ ((1 - t') x, t' y)`, `t' = max(0, t - s (1 - t))`, of the
join `X * Y`. -/
def joinDeformation : C(I × MilnorJoinPair X Y, MilnorJoinPair X Y) where
  toFun p := pair (joinShrink p.1 (p.2.weight true)) (le_max_left _ _)
    (joinShrink_le_one p.1.2.1 (weight_true_le_one p.2))
    (fun h => p.2.fst (lt_one_of_joinShrink_lt_one (weight_true_le_one p.2) h))
    fun h => p.2.snd (pos_of_joinShrink_pos p.1.2.1 (weight_true_le_one p.2) h)
  continuous_toFun := by
    have hw : Continuous fun p : I × MilnorJoinPair X Y => p.2.weight true :=
      (IndexedMilnorJoin.continuous_weight true).comp _root_.continuous_snd
    refine continuous_pair ?_ ?_ ?_
    · exact continuous_const.max (hw.sub ((continuous_subtype_val.comp
        _root_.continuous_fst).mul (continuous_const.sub hw)))
    · exact MilnorJoinPair.continuous_fst.comp
        (f := fun p : {p : I × MilnorJoinPair X Y // 0 < 1 - joinShrink p.1 (p.2.weight true)} =>
          ⟨p.1.2, lt_one_of_joinShrink_lt_one (weight_true_le_one p.1.2) p.2⟩)
        ((_root_.continuous_snd.comp continuous_subtype_val).subtype_mk _)
    · exact MilnorJoinPair.continuous_snd.comp
        (f := fun p : {p : I × MilnorJoinPair X Y // 0 < joinShrink p.1 (p.2.weight true)} =>
          ⟨p.1.2, pos_of_joinShrink_pos p.1.1.2.1 (weight_true_le_one p.1.2) p.2⟩)
        ((_root_.continuous_snd.comp continuous_subtype_val).subtype_mk _)

theorem weight_joinDeformation (p : I × MilnorJoinPair X Y) :
    (joinDeformation p).weight true = joinShrink p.1 (p.2.weight true) :=
  rfl

variable (G X Y) in
/-- `X ⊆ X * Y` is a closed `G`-cofibration. -/
theorem isGCofibration_joinLeft : IsGCofibration G (joinLeft G X Y : Set (MilnorJoinPair X Y)) := by
  refine isGCofibration_of_deformation
    (⟨fun z => 2 * z.weight true, continuous_const.mul (IndexedMilnorJoin.continuous_weight true)⟩)
    joinDeformation (fun _ _ => rfl) (fun z => mul_nonneg zero_le_two (z.nonneg true))
    (fun z => ?_) (fun t g z => ext' rfl (fun _ _ => rfl) fun _ _ => rfl) (fun z => ?_)
    (fun t z hz => ?_) fun z hz => ?_
  · change z.weight true = 0 ↔ 2 * z.weight true = 0
    simp
  · refine ext' ?_ (fun _ _ => rfl) fun _ _ => rfl
    change joinShrink ((0 : I) : ℝ) _ = _
    simp only [joinShrink, Icc.coe_zero, zero_mul, sub_zero]
    exact max_eq_right (z.nonneg true)
  · have hz : z.weight true = 0 := hz
    refine ext' ?_ (fun _ _ => rfl) fun _ _ => rfl
    change joinShrink (t : ℝ) _ = _
    rw [hz, joinShrink]
    exact max_eq_left (by have := t.2.1; linarith)
  · have hz : 2 * z.weight true < 1 := hz
    change joinShrink ((1 : I) : ℝ) _ = 0
    exact max_eq_left (by rw [Icc.coe_one]; linarith)

omit [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y] in
theorem pos_of_mem_joinLeft (z : joinLeft G X Y) : 0 < 1 - z.1.weight true := by
  rw [show z.1.weight true = 0 from z.2]
  norm_num

variable (G X Y) in
/-- The projection of `X ⊆ X * Y` onto `X`. -/
def joinLeftFst : EquivariantMap G (joinLeft G X Y) X where
  toFun z := z.1.fst (pos_of_mem_joinLeft z)
  continuous_toFun := by
    have h1 : Continuous fun z : joinLeft G X Y =>
        (⟨z.1, pos_of_mem_joinLeft z⟩ : {z : MilnorJoinPair X Y // 0 < 1 - z.weight true}) :=
      continuous_subtype_val.subtype_mk _
    exact MilnorJoinPair.continuous_fst.comp h1
  map_smul' _ _ := rfl

variable (G X Y) in
/-- The inclusion `x ↦ (1 x, 0 y)` of `X` in `X * Y`. -/
def joinLeftIncl : EquivariantMap G X (joinLeft G X Y) where
  toFun x := ⟨pair 0 le_rfl zero_le_one (fun _ => x) (fun h => absurd h (lt_irrefl _)), rfl⟩
  continuous_toFun := by
    refine (continuous_pair continuous_const continuous_subtype_val ?_).subtype_mk _
    have : IsEmpty {x : X // (0 : ℝ) < 0} := ⟨fun x => lt_irrefl _ x.2⟩
    exact continuous_of_const fun z => isEmptyElim z
  map_smul' _ _ := Subtype.ext (ext' rfl (fun _ _ => rfl) fun h => absurd h (lt_irrefl _))

variable (G X Y) in
/-- The `G`-homeomorphism from `X ⊆ X * Y` to `X`, as a `G`-homotopy equivalence. -/
def joinLeftEquiv : EquivariantHomotopyEquiv G (joinLeft G X Y) X where
  toFun := joinLeftFst G X Y
  invFun := joinLeftIncl G X Y
  left_inv := by
    have : (joinLeftIncl G X Y).comp (joinLeftFst G X Y) = EquivariantMap.id G _ :=
      EquivariantMap.ext fun z => Subtype.ext (ext' (show (0 : ℝ) = _ from z.2.symm)
        (fun _ _ => rfl) fun h => absurd h (lt_irrefl _))
    exact this ▸ .refl _
  right_inv := by
    have : (joinLeftFst G X Y).comp (joinLeftIncl G X Y) = EquivariantMap.id G _ :=
      EquivariantMap.ext fun _ => rfl
    exact this ▸ .refl _

end Join

section FamilyPair

variable [IsTopologicalGroup G] (𝔉₁ 𝔉₂ : Set (Subgroup G))

/-- **The pair of classifying spaces `(E𝔉₁, E𝔉₂)`** for families `𝔉₂ ⊆ 𝔉₁`: the pair
`(E𝔉₂ * E𝔉₁, E𝔉₂)`. -/
def familyPair : GTopPair G where
  carrier := MilnorJoinPair (FamilyClassifyingSpace 𝔉₂) (FamilyClassifyingSpace 𝔉₁)
  sub := joinLeft G _ _

theorem isGCofibration_familyPair :
    IsGCofibration G ((familyPair 𝔉₁ 𝔉₂).sub : Set (familyPair 𝔉₁ 𝔉₂).carrier) :=
  isGCofibration_joinLeft G _ _

variable {𝔉₁ 𝔉₂}

/-- For `𝔉₂ ⊆ 𝔉₁` the pair `(E𝔉₂ * E𝔉₁, E𝔉₂)` is a pair of classifying spaces for `𝔉₁`
and `𝔉₂`. -/
theorem isFamilyPair_familyPair (h : 𝔉₂ ⊆ 𝔉₁) : IsFamilyPair 𝔉₁ 𝔉₂ (familyPair 𝔉₁ 𝔉₂) :=
  .of_isGCofibration
    ⟨joinClassifyingEquiv ((isFamilyNumerable_familyClassifyingSpace 𝔉₂).mono h)⟩
    ⟨joinLeftEquiv G _ _⟩ (isGCofibration_familyPair 𝔉₁ 𝔉₂)

omit [IsTopologicalGroup G] in
/-- For `𝔉₂ = ∅` one may take the pair `(E𝔉₁, ∅)`. -/
theorem IsFamilyClassifying.isFamilyPair_ofSpace {E : Type u} [TopologicalSpace E] [MulAction G E]
    [ContinuousSMul G E] (hE : IsFamilyClassifying 𝔉₁ E) :
    IsFamilyPair 𝔉₁ ∅ (GTopPair.ofSpace E) where
  space := hE
  sub := by
    have h1 : IsEmpty (FamilyClassifyingSpace (∅ : Set (Subgroup G))) := ⟨fun z => by
      obtain ⟨K, hK, -⟩ :=
        (isFamilyNumerable_familyClassifyingSpace (∅ : Set (Subgroup G))).exists_stabilizer_le z
      exact hK⟩
    have h2 : IsEmpty (⊥ : SubMulAction G E) := ⟨fun z => z.2⟩
    let f : EquivariantMap G (⊥ : SubMulAction G E)
        (FamilyClassifyingSpace (∅ : Set (Subgroup G))) :=
      ⟨⟨fun z => h2.elim z, continuous_of_const fun z => h2.elim z⟩, fun _ z => h2.elim z⟩
    let f' : EquivariantMap G (FamilyClassifyingSpace (∅ : Set (Subgroup G)))
        (⊥ : SubMulAction G E) :=
      ⟨⟨fun z => h1.elim z, continuous_of_const fun z => h1.elim z⟩, fun _ z => h1.elim z⟩
    have e1 : f'.comp f = EquivariantMap.id G _ := EquivariantMap.ext fun z => h2.elim z
    have e2 : f.comp f' = EquivariantMap.id G _ := EquivariantMap.ext fun z => h1.elim z
    exact ⟨⟨f, f', e1 ▸ .refl _, e2 ▸ .refl _⟩⟩
  halo := isGHaloRetract_bot

end FamilyPair

/-! ### The homology theories -/

namespace GHomologyTheory

open GTopPair

variable (h : GHomologyTheory.{v} G)

section Independence

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E E' : GTopPair G}

/-- A homotopy equivalence of pairs `E → E'` induces isomorphisms `h_q(E × P) ≅ h_q(E' × P)`. -/
theorem isIsoOn_relativeMap_of_gHomotopic (hE : IsGHaloRetract E.sub) (hE' : IsGHaloRetract E'.sub)
    {e : E ⟶ E'} {e' : E' ⟶ E} (h₁ : GHomotopic (e ≫ e') (𝟙 E)) (h₂ : GHomotopic (e' ≫ e) (𝟙 E'))
    (P : GTopPair G) : (h.relativeMap hE hE' e).IsIsoOn P := fun q =>
  h.bijective_map_of_gHomotopic q (prodMap e (𝟙 P)) (prodMap e' (𝟙 P)) (h₁.prodMap_left P)
    (h₂.prodMap_left P)

/-- **Independence of the choice of `(E𝔉₁, E𝔉₂)`**: for two pairs of classifying spaces there is a
natural isomorphism of homology theories `h_q(E × -) ≅ h_q(E' × -)`, and every `G`-map of pairs
`E → E'` induces the same one. -/
theorem exists_iso_of_isFamilyPair (hE : IsFamilyPair 𝔉₁ 𝔉₂ E) (hE' : IsFamilyPair 𝔉₁ 𝔉₂ E') :
    ∃ t : Hom (h.relative E hE.halo) (h.relative E' hE'.halo), (∀ P, t.IsIsoOn P) ∧
      ∀ (e : E ⟶ E') q P, ((h.relativeMap hE.halo hE'.halo e).app q).app P = (t.app q).app P := by
  obtain ⟨f, f', h₁, h₂, hu⟩ := hE.exists_equivalence hE'
  exact ⟨h.relativeMap hE.halo hE'.halo f,
    h.isIsoOn_relativeMap_of_gHomotopic hE.halo hE'.halo h₁ h₂,
    fun e q P => h.relativeMap_eq_of_gHomotopic hE.halo hE'.halo (hu e) q P⟩

end Independence

/-- **The homology theory `h_n[𝔉₁, 𝔉₂]`** (tom Dieck, *Transformation Groups*, p. 150):
`h_n[𝔉₁, 𝔉₂](X, A) = h_n((E𝔉₁, E𝔉₂) × (X, A))`. -/
def familyTheory [IsTopologicalGroup G] (𝔉₁ 𝔉₂ : Set (Subgroup G)) : GHomologyTheory.{v} G :=
  h.relative (familyPair 𝔉₁ 𝔉₂) (isGCofibration_familyPair 𝔉₁ 𝔉₂).isGHaloRetract

/-- The natural transformation `t[𝔉₁, 𝔉₂]` induced by `t : h → k`. -/
def Hom.familyTheory [IsTopologicalGroup G] {h k : GHomologyTheory.{v} G} (t : Hom h k)
    (𝔉₁ 𝔉₂ : Set (Subgroup G)) : Hom (h.familyTheory 𝔉₁ 𝔉₂) (k.familyTheory 𝔉₁ 𝔉₂) :=
  t.relative _ _

theorem IsAdditive.familyTheory [IsTopologicalGroup G] {h : GHomologyTheory.{v} G}
    (hh : h.IsAdditive) (𝔉₁ 𝔉₂ : Set (Subgroup G)) : (h.familyTheory 𝔉₁ 𝔉₂).IsAdditive :=
  hh.relative _ _

/-- The projection `E × (X, A) → (X, A)`. -/
abbrev projPair (E : Type u) [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
    (P : GTopPair G) : prodPair (ofSpace E) P ⟶ P where
  toMap :=
    { toFun := fun p => p.2
      continuous_toFun := continuous_snd
      map_smul' := fun _ _ => rfl }
  mapsTo _ hp := hp.resolve_left fun h => h

theorem d_map_projPair (E : Type u) [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
    (P : GTopPair G) (q : ℤ) (z : (h.h (q + 1)).obj (prodPair (ofSpace E) P)) :
    h.d q P (h.map (q + 1) (projPair E P) z) =
      h.map q (projPair E (ofSpace P.sub))
        (h.relativeD (E := ofSpace E) isGHaloRetract_bot P q z) := by
  let C := leftSub (ofSpace E) P
  let W := prodSub (ofSpace E) P
  let r : within W C ⟶ ofSpace P.sub :=
    ⟨⟨⟨fun x : W => ⟨x.1.2, x.2.resolve_left fun h => h⟩, by fun_prop⟩, fun _ _ => rfl⟩,
      fun x hx => (hx.elim (fun h => h) fun h => h : False)⟩
  have h1 : h.map q (projPair E (ofSpace P.sub))
      (h.relativeD (E := ofSpace E) isGHaloRetract_bot P q z) = h.map q r
      (h.map q (leftExcision (ofSpace E) P)
        (h.relativeD (E := ofSpace E) isGHaloRetract_bot P q z)) :=
    (h.map_map q (leftExcision (ofSpace E) P) r _).symm
  rw [h1, h.map_leftExcision_relativeD, tripleδ, AddMonoidHom.comp_apply, h.d_map, map_map]
  rfl

/-- The natural transformation `h_q(E × (X, A)) → h_q(X, A)` given by the projection. -/
def projection (E : Type u) [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] :
    Hom (h.relative (ofSpace E) isGHaloRetract_bot) h where
  app q :=
    { app := fun P => (h.h q).map (projPair E P)
      naturality := fun P P' f => by
        ext z
        exact (h.map_map q (prodMap (𝟙 (ofSpace E)) f) (projPair E P') z).trans
          (h.map_map q (projPair E P) f z).symm }
  comm q P := by
    ext z
    exact h.d_map_projPair E P q z

/-- If `G ∈ 𝔉`, for example if `𝔉` consists of all closed subgroups, then
`h_q[𝔉](X, A) ≅ h_q(X, A)`. -/
theorem isIsoOn_projection {𝔉 : Set (Subgroup G)} (h𝔉 : ⊤ ∈ 𝔉) {E : Type u} [TopologicalSpace E]
    [MulAction G E] [ContinuousSMul G E] (hE : IsFamilyClassifying 𝔉 E) (P : GTopPair G) :
    (h.projection E).IsIsoOn P := fun q => by
  obtain ⟨x₀, hx₀, -⟩ := exists_equivariantHomotopic_const (𝔉 := 𝔉) h𝔉
  let e₀ : E := hE.some.invFun x₀
  have he₀ : ∀ g : G, g • e₀ = e₀ := fun g => by
    rw [← hE.some.invFun.map_smul, hx₀]
  obtain ⟨K⟩ := hE.equivariantHomotopic (EquivariantMap.constOfFixed G E e₀ he₀)
    (EquivariantMap.id G E)
  let i : P ⟶ prodPair (ofSpace E) P :=
    ⟨⟨⟨fun x => (e₀, x), by fun_prop⟩, fun g x => Prod.ext (he₀ g).symm rfl⟩, fun _ hx => Or.inr hx⟩
  refine h.bijective_map_of_gHomotopic q (projPair E P) i ?_ ?_
  · exact ⟨⟨fun p => (K (p.1, p.2.1), p.2.2), (K.continuous.comp (by fun_prop)).prodMk
      (by fun_prop)⟩, fun x => Prod.ext (K.apply_zero _) rfl, fun x => Prod.ext (K.apply_one _) rfl,
      fun t g x => Prod.ext (K.map_smul t g x.1) rfl, fun t x hx => hx⟩
  · exact .refl _

end GHomologyTheory

end TopComb
