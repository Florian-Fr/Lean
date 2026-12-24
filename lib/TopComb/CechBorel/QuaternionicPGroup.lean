module

public import TopComb.CechBorel.ProjectiveCircle
public import TopComb.CechBorel.QuaternionicPrime

/-!
# Actions of `3`-groups on cohomology quaternionic projective spaces

Let a finite `3`-group `Q` act on the finitistic space `X ∼₃ Pʰ(4)`. At most one component `C` of
the fixed set has the type `C ∼₃ Pᵏ(4)`, `k ≥ 1` (`CechBorel.eq_of_quaternionic_components_pGroup`).
If `h ≥ 3`, or `h = 2` and `P¹` does not vanish on `Ȟ⁴(X; ℤ₃)`, then the restriction
`Ȟ⁴(X; ℤ₃) → Ȟ⁴(C; ℤ₃)` is an isomorphism for every component `C ∼₃ Pᵏ(2)`, `k ≥ 2`
(`CechBorel.bijective_of_complex_component_pGroup`).

This is Corollary VII.3.7 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), pp. 387–388. The proof is by induction on the order, along a normal subgroup `H` of
order `3`: the component of `X^Q` at a fixed point `x` is a component of the fixed set of `Q/H` on
the component of `X^H` at `x` (`CechBorel.exists_homeomorph_componentSub`).
-/

@[expose] public section

noncomputable section

open MulAction Set TopComb.Smith

universe u

namespace TopComb.CechBorel

section Reduction

variable {Q : Type*} [Group Q] (H : Subgroup Q) [H.Normal] {X : Type u} [TopologicalSpace X]
  [MulAction Q X] [ContinuousConstSMul Q X] {x : X} (hx : x ∈ fixedPoints Q X)

/-- A fixed point of `Q` as a point of `X^H`. -/
def fixedPointOf : fixedPoints H X := ⟨x, fun g => hx g⟩

/-- **The component of `X^H` at a fixed point of `Q`**, with the action of `Q/H`. -/
def componentSub : SubMulAction (Q ⧸ H) (fixedPoints H X) where
  carrier := Cech.componentSet (ConnectedComponents.mk (fixedPointOf H hx))
  smul_mem' q z hz := by
    have hy : q • fixedPointOf H hx = fixedPointOf H hx := by
      induction q using QuotientGroup.induction_on with | H g => ?_
      exact Subtype.ext (hx g)
    rw [Cech.componentSet_mk] at hz ⊢
    have h1 := (continuous_const_smul q).image_connectedComponent_subset (fixedPointOf H hx)
      ⟨z, hz, rfl⟩
    rwa [hy] at h1

/-- Fixed points of `Q` in the component of `X^H` are fixed points of `Q/H`. -/
theorem mem_fixedPoints_componentSub {y : X} (hy : y ∈ fixedPoints Q X)
    (h : fixedPointOf H hy ∈ componentSub H hx) :
    (⟨fixedPointOf H hy, h⟩ : componentSub H hx) ∈ fixedPoints (Q ⧸ H) (componentSub H hx) := by
  intro q
  induction q using QuotientGroup.induction_on with | H g => ?_
  exact Subtype.ext (Subtype.ext (hy g))

/-- **Components in two steps**: for a fixed point `d` of `Q/H` in the component `D` of `X^H`, the
component of `X^Q` at `d` is homeomorphic to the component of `D^{Q/H}` at `d`. -/
theorem exists_homeomorph_componentSub {d : componentSub H hx}
    (hd : d ∈ fixedPoints (Q ⧸ H) (componentSub H hx)) :
    ∃ e : connectedComponentIn (fixedPoints Q X) ((d : fixedPoints H X) : X) ≃ₜ
        connectedComponentIn (fixedPoints (Q ⧸ H) (componentSub H hx)) d,
      ∀ w, (((e w : componentSub H hx) : fixedPoints H X) : X) = w := by
  let ι : componentSub H hx → X := fun z => ((z : fixedPoints H X) : X)
  have hι : Topology.IsEmbedding ι :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hF : ι '' fixedPoints (Q ⧸ H) (componentSub H hx) ⊆ fixedPoints Q X := by
    rintro _ ⟨z, hz, rfl⟩ g
    exact congrArg ι (hz (QuotientGroup.mk g))
  have hdQ : ι d ∈ fixedPoints Q X := hF (mem_image_of_mem ι hd)
  have hYQ : fixedPoints Q X ⊆ fixedPoints H X := fun z hz g => hz g
  have hc : connectedComponentIn (fixedPoints Q X) (ι d) ⊆
      ι '' fixedPoints (Q ⧸ H) (componentSub H hx) := by
    intro z hz
    have hzQ := connectedComponentIn_subset _ _ hz
    have h1 := connectedComponentIn_mono (ι d) hYQ hz
    rw [connectedComponentIn_eq_image (hYQ hdQ)] at h1
    obtain ⟨w, hw, rfl⟩ := h1
    have hw' : w ∈ componentSub H hx := by
      have h2 : (d : fixedPoints H X) ∈ Cech.componentSet
        (ConnectedComponents.mk (fixedPointOf H hx)) := d.2
      change w ∈ Cech.componentSet (ConnectedComponents.mk (fixedPointOf H hx))
      rw [Cech.componentSet_mk] at h2 ⊢
      rwa [connectedComponent_eq h2]
    refine ⟨⟨w, hw'⟩, fun q => ?_, rfl⟩
    induction q using QuotientGroup.induction_on with | H g => ?_
    exact Subtype.ext (Subtype.ext (hzQ g))
  have hS := image_connectedComponentIn hι hd hF hc
  let e := (hι.homeomorphImage (connectedComponentIn (fixedPoints (Q ⧸ H) (componentSub H hx))
    d)).trans (Homeomorph.setCongr hS)
  exact ⟨e.symm, fun w => congrArg Subtype.val (e.apply_symm_apply w)⟩

end Reduction

section Pieces

variable {p : ℕ} [Fact p.Prime] {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]

/-- **The length of a piece** of the same degree: if `f : Z → X`, `X ∼_p Pʰ(n)`, `Z ∼_p Pᵏ(n)`, is
an isomorphism on `Ȟⁿ`, then `k ≤ h`. -/
theorem le_of_bijective_groupMap {f : Z → X} (hf : Continuous f) {h k n : ℕ} (hn : 1 ≤ n)
    (hX : Cech.IsCohomologyProjectiveSpace (ZMod p) X h n)
    (hZ : Cech.IsCohomologyProjectiveSpace (ZMod p) Z k n)
    (hb : 1 ≤ k → Function.Bijective (Cech.groupMap (R := ZMod p) hf n)) : k ≤ h := by
  by_contra hlt
  have hbk := hb (by omega)
  have h1 := finrank_cohomologyGroup_eq_one hZ (by omega) hn
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have := subsingleton_of_projective_zero hX hn
    have := hbk.2.subsingleton
    rw [Module.finrank_zero_of_subsingleton] at h1
    omega
  obtain ⟨a, ha⟩ := id hX
  obtain ⟨b, hb'⟩ := id hZ
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact generator_pow_ne_zero ha (j := 1) hh (by rw [pow_one, map_zero])
  refine pow_ne_zero_of_generator hn hb'
    (fun h0 => ha0 (hbk.1 (h0.trans (map_zero _).symm)) :
      Cech.groupMap (R := ZMod p) hf n a ≠ 0) (j := h + 1) (by omega) ?_
  rw [← Cech.cohomologyRingMap_of, ← map_pow, ha.pow_eq_zero, map_zero]

omit [Fact p.Prime] in
/-- Composites of isomorphisms on `Ȟⁿ`, up to a homeomorphism of the source. -/
theorem bijective_groupMap_comp_homeomorph {W V : Type u} [TopologicalSpace W] [TopologicalSpace V]
    {f : Z → X} {hf : Continuous f} {g : W → Z} {hg : Continuous g} (e : V ≃ₜ W) {q : V → X}
    (hq : Continuous q) (h : ∀ v, q v = f (g (e v))) {n : ℕ}
    (h1 : Function.Bijective (Cech.groupMap (R := ZMod p) hf n))
    (h2 : Function.Bijective (Cech.groupMap (R := ZMod p) hg n)) :
    Function.Bijective (Cech.groupMap (R := ZMod p) hq n) := by
  obtain rfl : q = (f ∘ g) ∘ e := funext h
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp
    ((Cech.bijective_groupMap_homeomorph e n).comp (h2.comp h1))
  exact (congrArg (Cech.groupMap (R := ZMod p) e.continuous n)
    (Cech.groupMap_comp hg hf (hf.comp hg) x).symm).trans
      (Cech.groupMap_comp e.continuous (hf.comp hg) hq x).symm

end Pieces

section Three

/-- **The first step**: for an action of a group of order `3` on `X ∼₃ Pʰ(4)`, the component of a
fixed point is a piece `C ∼₃ Pᵏ(m)` with `k ≤ h`, and the condition of Theorem VII.3.6 gives the
isomorphism on `Ȟ⁴` for `m = 2`, `k ≥ 2`, and the same condition on `C` for `m = 4`, `k ≥ 2`. -/
theorem exists_quaternionic_piece_prime {G : Type} [Group G] (hG : Nat.card G = 3) {X : Type u}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : Cech.Finitistic X) {h : ℕ} (hP : Cech.IsCohomologyProjectiveSpace (ZMod 3) X h 4)
    (C : ConnectedComponents (fixedPoints G X)) :
    ∃ k m, IsProjectivePiece 3 (continuous_subtype_val.comp continuous_subtype_val : Continuous
      ((Subtype.val : fixedPoints G X → X) ∘
        (Subtype.val : Cech.componentSet C → fixedPoints G X))) 4 k m ∧ k ≤ h ∧
      (QuaternionicCondition X h → 2 ≤ k → m = 2 → Function.Bijective (Cech.groupMap (R := ZMod 3)
        (continuous_subtype_val.comp continuous_subtype_val : Continuous
          ((Subtype.val : fixedPoints G X → X) ∘
            (Subtype.val : Cech.componentSet C → fixedPoints G X))) 4)) ∧
      (QuaternionicCondition X h → 2 ≤ k → m = 4 →
        QuaternionicCondition (Cech.componentSet C) k) := by
  have hF : (fixedPoints G X).Nonempty :=
    (Cech.nonempty_componentSet C).elim fun x _ => ⟨x, x.2⟩
  obtain ⟨k, m, h1⟩ := exists_isProjectivePiece_prime hG hX (by omega) hP C
  obtain ⟨a, f, v, h', n', R⟩ := exists_quaternionicRelations (by omega) hG hX hP hF
  have hk : h' C = k := by
    obtain ⟨b, hb⟩ := h1.projective
    obtain ⟨b', hb'⟩ := R.projective C
    exact Nat.succ_injective (hb'.finrank_eq.symm.trans hb.finrank_eq)
  refine ⟨k, m, h1, hk ▸ R.le C, fun H hk2 hm => ?_, fun H hk2 hm => ?_⟩
  · exact bijective_of_complex_component hG hX hP H hk2 (hm ▸ h1.projective)
  · obtain ⟨-, h2⟩ := projective_type_unique (by omega) h1.one_le
      (fun h => by rcases R.type C h with h | h <;> omega) h1.projective (R.projective C)
    exact hk ▸ R.condition H (hk ▸ hk2) (h2.trans hm)

/-- **`3`-groups on `X ∼₃ Pʰ(4)`, by induction on the order.** The component `S` of a fixed point
has a type `S ∼₃ Pᵏ(m)` with `k ≤ h`, and `Ȟ⁴(X; ℤ₃) → Ȟ⁴(S; ℤ₃)` is an isomorphism for `k ≥ 2`
under the condition of Theorem VII.3.6. Two fixed points whose components have the types `Pᵏ(4)` and
`Pˡ(4)` with `k, l ≥ 1` have the same component. -/
theorem quaternionic_of_card (N : ℕ) : ∀ {Q : Type} [Group Q] [Finite Q],
    Nat.card Q = N → IsPGroup 3 Q → ∀ {X : Type u} [TopologicalSpace X] [T2Space X]
      [ParacompactSpace X] [MulAction Q X] [ContinuousConstSMul Q X], Cech.Finitistic X →
      ∀ {h : ℕ}, Cech.IsCohomologyProjectiveSpace (ZMod 3) X h 4 →
      (∀ x ∈ fixedPoints Q X, ∃ k m, IsProjectivePiece 3 (continuous_subtype_val :
        Continuous (Subtype.val : connectedComponentIn (fixedPoints Q X) x → X)) 4 k m ∧ k ≤ h ∧
          (QuaternionicCondition X h → 2 ≤ k → Function.Bijective (Cech.groupMap (R := ZMod 3)
            (continuous_subtype_val : Continuous
              (Subtype.val : connectedComponentIn (fixedPoints Q X) x → X)) 4))) ∧
      ∀ x ∈ fixedPoints Q X, ∀ y ∈ fixedPoints Q X, ∀ k l, 1 ≤ k → 1 ≤ l →
        Cech.IsCohomologyProjectiveSpace (ZMod 3) (connectedComponentIn (fixedPoints Q X) x) k 4 →
        Cech.IsCohomologyProjectiveSpace (ZMod 3) (connectedComponentIn (fixedPoints Q X) y) l 4 →
        y ∈ connectedComponentIn (fixedPoints Q X) x := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro Q _ _ hN hQ X _ _ _ _ _ hX h hP
  rcases subsingleton_or_nontrivial Q with hsub | hnt
  · have := connectedSpace_of_projective (by omega) hP
    have hF : fixedPoints Q X = univ := eq_univ_of_forall fun y g => by
      rw [Subsingleton.elim g 1, one_smul]
    have hS : ∀ x, connectedComponentIn (fixedPoints Q X) x = univ := fun x => by
      rw [hF, connectedComponentIn_univ]
      exact PreconnectedSpace.connectedComponent_eq_univ x
    refine ⟨fun x hx => ?_, fun x _ y _ _ _ _ _ _ _ => hS x ▸ mem_univ y⟩
    have hid : Function.Bijective (Cech.groupMap (R := ZMod 3) (continuous_id : Continuous
        (id : X → X)) 4) := (congrArg Function.Bijective (funext fun y =>
          (Cech.groupMap_id _ y).symm)).mp Function.bijective_id
    have h1 : IsProjectivePiece 3 (continuous_id : Continuous (id : X → X)) 4 h 4 :=
      ⟨by omega, le_rfl, hP, fun _ => id, fun _ _ => hid⟩
    have h2 := h1.of_homeomorph ((Homeomorph.setCongr (hS x)).trans (Homeomorph.Set.univ X))
      continuous_subtype_val fun _ => rfl
    exact ⟨h, 4, h2, le_rfl, fun _ hh => h2.bijective (by omega) rfl⟩
  · obtain ⟨H, hHn, hHp⟩ := Smith.exists_normal_subgroup_card_eq_prime hQ
    have hlt := hN ▸ Cech.card_quotient_lt_of_card_eq_prime H hHp
    have hQH := hQ.to_quotient H
    -- the component of `X^H` at a fixed point
    have hDc : ∀ {x : X} (hx : x ∈ fixedPoints Q X),
        IsClosed (componentSub H hx : Set (fixedPoints H X)) := fun hx =>
      Cech.isClosed_componentSet _
    have hD1 : ∀ {x : X} (hx : x ∈ fixedPoints Q X), ParacompactSpace (componentSub H hx) :=
      fun hx => (hDc hx).isClosedEmbedding_subtypeVal.paracompactSpace
    have hD2 : ∀ {x : X} (hx : x ∈ fixedPoints Q X),
        ContinuousConstSMul (Q ⧸ H) (componentSub H hx) := fun hx => ⟨fun q =>
      ((continuous_const_smul q).comp continuous_subtype_val).subtype_mk _⟩
    have hD3 : ∀ {x : X} (hx : x ∈ fixedPoints Q X), Cech.Finitistic (componentSub H hx) :=
      fun hx => hX.fixedPoints.subtype_of_isClosed (hDc hx)
    have hmem : ∀ {x : X} (hx : x ∈ fixedPoints Q X), fixedPointOf H hx ∈ componentSub H hx :=
      fun hx => rfl
    refine ⟨fun x hx => ?_, fun x hx y hy k l hk hl hxk hyl => ?_⟩
    · have := hD1 hx
      have := hD2 hx
      have hd := mem_fixedPoints_componentSub H hx hx (hmem hx)
      obtain ⟨e, he⟩ := exists_homeomorph_componentSub H hx hd
      obtain ⟨k₁, m₁, h₁, hk₁, hb₁, hc₁⟩ := exists_quaternionic_piece_prime hHp hX hP
        (ConnectedComponents.mk (fixedPointOf H hx))
      have hm₁ : m₁ = 2 ∨ m₁ = 4 := by
        have h2 := h₁.one_le
        have h3 := h₁.le
        obtain ⟨j, hj⟩ := h₁.even (by omega) (by decide)
        omega
      rcases hm₁ with rfl | rfl
      · obtain ⟨k₂, m₂, h₂⟩ := exists_isProjectivePiece_pGroup hQH (hD3 hx) h₁.one_le
          h₁.projective hd
        have hm₂ : m₂ = 2 := by
          have h2 := h₂.one_le
          have h3 := h₂.le
          obtain ⟨j, hj⟩ := h₂.even (by omega) (by decide)
          omega
        subst hm₂
        have hk₂ : k₂ ≤ k₁ := le_of_bijective_groupMap _ (by omega) h₁.projective h₂.projective
          fun h => h₂.bijective h rfl
        have h3 := (h₁.comp h₂).of_homeomorph e continuous_subtype_val fun w => (he w).symm
        refine ⟨k₂, 2, h3, hk₂.trans hk₁, fun Hc hk => ?_⟩
        have h4 := bijective_degree_four_of_two _ (by omega) hk h₁.projective h₂.projective
          (h₂.bijective (by omega) rfl).1
        exact bijective_groupMap_comp_homeomorph e continuous_subtype_val (fun w => (he w).symm)
          (hb₁ Hc (by omega) rfl) h4
      · obtain ⟨k₂, m₂, h₂, hk₂, hb₂⟩ := (ih _ hlt rfl hQH (hD3 hx) h₁.projective).1 _ hd
        have h3 := (h₁.comp h₂).of_homeomorph e continuous_subtype_val fun w => (he w).symm
        refine ⟨k₂, m₂, h3, hk₂.trans hk₁, fun Hc hk => ?_⟩
        exact bijective_groupMap_comp_homeomorph e continuous_subtype_val (fun w => (he w).symm)
          (h₁.bijective (by omega) rfl) (hb₂ (hc₁ Hc (by omega) rfl) hk)
    · -- the component of `X^H` has the type `Pʲ(4)`, `j ≥ 1`
      have hD : ∀ {z : X} (hz : z ∈ fixedPoints Q X) {k : ℕ}, 1 ≤ k →
          Cech.IsCohomologyProjectiveSpace (ZMod 3)
            (connectedComponentIn (fixedPoints Q X) z) k 4 → ∃ j, 1 ≤ j ∧
              Cech.IsCohomologyProjectiveSpace (ZMod 3) (componentSub H hz) j 4 := by
        intro z hz k hk hzk
        have := hD1 hz
        have := hD2 hz
        have hd := mem_fixedPoints_componentSub H hz hz (hmem hz)
        obtain ⟨e, he⟩ := exists_homeomorph_componentSub H hz hd
        obtain ⟨k₁, m₁, h₁⟩ := exists_isProjectivePiece_prime hHp hX (by omega) hP
          (ConnectedComponents.mk (fixedPointOf H hz))
        obtain ⟨k₂, m₂, h₂⟩ := exists_isProjectivePiece_pGroup hQH (hD3 hz) h₁.one_le
          h₁.projective hd
        obtain ⟨rfl, rfl⟩ := projective_type_unique hk (by omega) (fun _ => h₂.one_le) hzk
          (h₂.projective.of_homeomorph e)
        obtain rfl : m₁ = 4 := le_antisymm h₁.le h₂.le
        exact ⟨k₁, hk.trans (le_of_bijective_groupMap _ (by omega) h₁.projective h₂.projective
          fun h => h₂.bijective h rfl), h₁.projective⟩
      have := hD1 hx
      have := hD2 hx
      obtain ⟨i, hi, hDi⟩ := hD hx hk hxk
      obtain ⟨j, hj, hDj⟩ := hD hy hl hyl
      have hCC : ConnectedComponents.mk (fixedPointOf H hx) =
          ConnectedComponents.mk (fixedPointOf H hy) :=
        eq_of_quaternionic_components hHp hX hP hi hj hDi hDj
      have hyD : fixedPointOf H hy ∈ componentSub H hx := hCC.symm
      have hd := mem_fixedPoints_componentSub H hx hx (hmem hx)
      have hd' := mem_fixedPoints_componentSub H hx hy hyD
      obtain ⟨e, he⟩ := exists_homeomorph_componentSub H hx hd
      obtain ⟨e', -⟩ := exists_homeomorph_componentSub H hx hd'
      have h1 := (ih _ hlt rfl hQH (hD3 hx) hDi).2 _ hd _ hd' k l hk hl
        (hxk.of_homeomorph e.symm) (hyl.of_homeomorph e'.symm)
      have h2 := he (e.symm ⟨_, h1⟩)
      rw [e.apply_symm_apply] at h2
      rw [show y = _ from h2]
      exact (e.symm ⟨_, h1⟩).2

variable {Q : Type} [Group Q] [Finite Q] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction Q X] [ContinuousConstSMul Q X]

/-- **At most one component of quaternionic type for `3`-groups** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary VII.3.7, p. 387). Let the finite `3`-group `Q` act on the
finitistic space `X ∼₃ Pʰ(4)`. Then at most one component `C` of the fixed set has the type
`C ∼₃ Pᵏ(4)` with `k ≥ 1`. The fixed set is written as a set `S`. -/
theorem eq_of_quaternionic_components_pGroup (hQ : IsPGroup 3 Q) (hX : Cech.Finitistic X) {h : ℕ}
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod 3) X h 4) {S : Set X} (hS : fixedPoints Q X = S)
    {C C' : ConnectedComponents S} {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hC : Cech.IsCohomologyProjectiveSpace (ZMod 3) (Cech.componentSet C) k 4)
    (hC' : Cech.IsCohomologyProjectiveSpace (ZMod 3) (Cech.componentSet C') k' 4) : C = C' := by
  subst hS
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C'
  obtain ⟨e, -⟩ := exists_homeomorph_componentSet (fixedPoints Q X) x
  obtain ⟨e', -⟩ := exists_homeomorph_componentSet (fixedPoints Q X) y
  have h1 := (quaternionic_of_card _ rfl hQ hX hP).2 x x.2 y y.2 k k' hk hk'
    (hC.of_homeomorph e.symm) (hC'.of_homeomorph e'.symm)
  rw [connectedComponentIn_eq_image x.2] at h1
  obtain ⟨z, hz, hzy⟩ := h1
  obtain rfl : z = y := Subtype.ext hzy
  exact (ConnectedComponents.coe_eq_coe'.2 hz).symm

/-- **The restriction to a component of complex type for `3`-groups** (Bredon, *Introduction to
Compact Transformation Groups*, Corollary VII.3.7, p. 387). Let the finite `3`-group `Q` act on the
finitistic space `X ∼₃ Pʰ(4)`, where `h ≥ 3`, or `h = 2` and `P¹` does not vanish on `Ȟ⁴(X; ℤ₃)`. If
a component `C` of the fixed set has the type `C ∼₃ Pᵏ(2)`, `k ≥ 2`, then the restriction
`Ȟ⁴(X; ℤ₃) → Ȟ⁴(C; ℤ₃)` is an isomorphism. -/
theorem bijective_of_complex_component_pGroup (hQ : IsPGroup 3 Q) (hX : Cech.Finitistic X) {h : ℕ}
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod 3) X h 4) (H : QuaternionicCondition X h)
    {C : ConnectedComponents (fixedPoints Q X)} {k : ℕ} (hk : 2 ≤ k)
    (hC : Cech.IsCohomologyProjectiveSpace (ZMod 3) (Cech.componentSet C) k 2) :
    Function.Bijective (Cech.groupMap (R := ZMod 3)
      (continuous_subtype_val.comp continuous_subtype_val : Continuous
        ((Subtype.val : fixedPoints Q X → X) ∘
          (Subtype.val : Cech.componentSet C → fixedPoints Q X))) 4) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨e, he⟩ := exists_homeomorph_componentSet (fixedPoints Q X) x
  obtain ⟨k₁, m₁, h₁, -, hb⟩ := (quaternionic_of_card _ rfl hQ hX hP).1 x x.2
  obtain ⟨b, hb'⟩ := hC
  obtain ⟨b', hb''⟩ := h₁.projective.of_homeomorph e
  have hkk : k₁ = k := Nat.succ_injective (hb''.finrank_eq.symm.trans hb'.finrank_eq)
  have hid : Function.Bijective (Cech.groupMap (R := ZMod 3) (continuous_id : Continuous
      (id : X → X)) 4) := (congrArg Function.Bijective (funext fun y =>
        (Cech.groupMap_id _ y).symm)).mp Function.bijective_id
  exact bijective_groupMap_comp_homeomorph e _ (fun w => (he w).symm) hid (hb H (hkk ▸ hk))

end Three

end TopComb.CechBorel
