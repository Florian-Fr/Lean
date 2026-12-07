module

public import TopologicalFLM.CoverBound
public import TopologicalFLM.DoubleCover
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM


variable {E B I : Type*} [TopologicalSpace B] [MetricSpace E] {p : C(E,B)} {τ : C(E,E)}

theorem IsDoubleCover.section_over (hp : IsDoubleCover p τ) (U : Set B) [ContractibleSpace U] :
    ∃ l : C(U,E), ∀ x, p (l x) = x.val := by
  obtain ⟨b, ⟨H⟩⟩ := id_nullhomotopic U
  obtain ⟨e,he⟩ := hp.onto b
  let K : C(unitInterval × U, B) := ⟨fun z => (H.symm z).val, continuous_subtype_val.comp H.symm.continuous⟩
  have h0 : ∀ x, K (0,x) = p e := fun x => (congrArg Subtype.val (H.symm.apply_zero x)).trans he.symm
  let L := hp.covering.liftHomotopy K (ContinuousMap.const U e) h0
  refine ⟨⟨fun x => L (1,x), by fun_prop⟩, fun x => ?_⟩
  exact (congrFun (hp.covering.liftHomotopy_lifts K (ContinuousMap.const U e) h0) (1,x)).trans
    (congrArg Subtype.val (H.symm.apply_one x))

variable [Fintype I] [Nonempty I]

/-- The transition signs on connected overlaps force crosspolytope rank at most one. -/
theorem IsDoubleCover.index_of_sections (hp : IsDoubleCover p τ)
    (U : I → Set B) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (hconn : ∀ i j, IsPreconnected (U i ∩ U j))
    (l : ∀ i, C(U i,E)) (hl : ∀ i x, p (l i x) = x.val) :
    index τ ≤ ↑(4*Real.log (2*(Fintype.card I : ℝ))^2 : ℝ) := by
  classical
  let S (i : I) := range (l i)
  have so (i : I) : IsOpen (S i) := by
    have h : IsOpenEmbedding (p ∘ l i) := by
      rw [show p ∘ l i = Subtype.val from funext (hl i)]
      exact (ho i).isOpenEmbedding_subtypeVal
    exact (hp.covering.isLocalHomeomorph.isOpenEmbedding_of_comp h (l i).continuous).isOpen_range
  have dis (i : I) (x : E) (hx : x ∈ S i) : τ x ∉ S i := by
    obtain ⟨a,rfl⟩ := hx
    rintro ⟨b,hb⟩
    have he : b = a := Subtype.ext (by rw [← hl, ← hl, hb, hp.deck])
    exact hp.free _ (by rw [← hb, he])
  have unique (i j : I) (x y : E) (hx : x ∈ S i) (hx' : x ∈ S j) (hy : y ∈ S i) (hy' : τ y ∈ S j) : False := by
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hx'
    obtain ⟨c,hc'⟩ := hy
    obtain ⟨d,hd⟩ := hy'
    have hab : a.val = b.val := by rw [← hl, ← hl, ha, hb]
    have hcd : c.val = d.val := by rw [← hl, ← hl, hc', hd, hp.deck]
    let D := U i ∩ U j
    let z : D := ⟨a.val,a.property,hab.symm ▸ b.property⟩
    let w : D := ⟨c.val,c.property,hcd.symm ▸ d.property⟩
    let f : D → E := fun z => l i ⟨z.val,z.property.1⟩
    let g : D → E := fun z => l j ⟨z.val,z.property.2⟩
    have : PreconnectedSpace D := Subtype.preconnectedSpace (hconn i j)
    have gb : g z = l j b := congrArg (l j) (Subtype.ext hab)
    have gd : g w = l j d := congrArg (l j) (Subtype.ext hcd)
    have he : f = g := hp.covering.eq_of_comp_eq
      ((l i).continuous.comp (continuous_subtype_val.subtype_mk _))
      ((l j).continuous.comp (continuous_subtype_val.subtype_mk _))
      (funext fun t => (hl i ⟨t.val,t.property.1⟩).trans (hl j ⟨t.val,t.property.2⟩).symm) z (ha.trans (gb.trans hb).symm)
    exact hp.free y ((gd.trans hd).symm.trans ((congrFun he w).symm.trans hc'))
  let G := Signed.data S hp.involutive dis
  have hr : Flag.RankLE G 1 := by
    intro C hC
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra h
    obtain ⟨h,h'⟩ := hC a ha b hb h
    obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := Signed.both hp.involutive h h'
    exact unique _ _ _ _ hx hx' hy hy'
  have hc' (x : E) : ∃ i, x ∈ Signed.family S τ i := by
    obtain ⟨i,hi⟩ := hc (p x)
    rcases hp.fiber x (l i ⟨p x,hi⟩) (hl i ⟨p x,hi⟩) with h|h
    · exact ⟨.inl i, _, h⟩
    · exact ⟨.inr i, _, h⟩
  have H := Flag.open_bound G hp.involutive (Signed.family S τ)
    (by rintro (i|i); exact so i; exact (so i).preimage τ.continuous) hc'
    (fun i x h => (Signed.sheet _ hp.involutive i x).mpr h)
    (fun i j x a b => ⟨x,a,b⟩) Nat.zero_lt_one hr
  simpa [Fintype.card_sum, two_mul] using H

theorem IsDoubleCover.index_of_contractible_cover (hp : IsDoubleCover p τ)
    (U : I → Set B) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (hcont : ∀ i, ContractibleSpace (U i)) (hconn : ∀ i j, IsPreconnected (U i ∩ U j)) :
    index τ ≤ ↑(4*Real.log (2*(Fintype.card I : ℝ))^2 : ℝ) := by
  have hh (i : I) := @IsDoubleCover.section_over _ _ _ _ _ _ hp (U i) (hcont i)
  choose l hl using hh
  exact hp.index_of_sections U ho hc hconn l hl

end TopologicalFLM
