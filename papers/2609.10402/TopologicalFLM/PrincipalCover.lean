module

public import TopologicalFLM.Projective
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.ConnectedCover

open Set Topology
variable {E B I G : Type*} [TopologicalSpace B] [TopologicalSpace E] [Group G] [MulAction G E]
variable {p : C(E,B)} {τ : C(E,E)}
theorem section_over (hp : IsQuotientCoveringMap p G) (U : Set B) [ContractibleSpace U] :
    ∃ l : C(U,E), ∀ x, p (l x) = x.val := by
  obtain ⟨b, ⟨H⟩⟩ := id_nullhomotopic U
  obtain ⟨e,he⟩ := hp.surjective b
  let K : C(unitInterval × U, B) := ⟨fun z => (H.symm z).val, continuous_subtype_val.comp H.symm.continuous⟩
  have h0 : ∀ x, K (0,x) = p e := fun x => (congrArg Subtype.val (H.symm.apply_zero x)).trans he.symm
  let L := hp.isCoveringMap.liftHomotopy K (ContinuousMap.const U e) h0
  refine ⟨⟨fun x => L (1,x), by fun_prop⟩, fun x => ?_⟩
  exact (congrFun (hp.isCoveringMap.liftHomotopy_lifts K (ContinuousMap.const U e) h0) (1,x)).trans
    (congrArg Subtype.val (H.symm.apply_one x))


theorem sections [Fintype I] [Nontrivial I] [NormalSpace E] (hp : IsCoveringMap p)
    (hi : Function.Involutive τ) (deck : ∀ x, p (τ x) = p x) (free : ∀ x, τ x ≠ x)
    (U : I → Set B) (ho : ∀ i, IsOpen (U i)) (hconn : ∀ i j, IsPreconnected (U i ∩ U j))
    (l : ∀ i, C(U i,E)) (hl : ∀ i x, p (l i x) = x.val)
    (s : Equiv.Perm I) (hs : Function.Involutive s)
    (he : ∀ i x, x ∈ range (l i) → τ x ∈ range (l (s i)))
    (hc : ∀ x, ∃ i, x ∈ range (l i)) :
    index τ ≤ ↑(4*Real.log (Fintype.card I : ℝ)^2 : ℝ) := by
  classical
  let S (i : I) := range (l i)
  have so (i : I) : IsOpen (S i) := by
    have h : IsOpenEmbedding (p ∘ l i) := by
      rw [show p ∘ l i = Subtype.val from funext (hl i)]
      exact (ho i).isOpenEmbedding_subtypeVal
    exact (hp.isLocalHomeomorph.isOpenEmbedding_of_comp h (l i).continuous).isOpen_range
  have dis (i : I) (x : E) (hx : x ∈ S i) : τ x ∉ S i := by
    obtain ⟨a,rfl⟩ := hx
    rintro ⟨b,hb⟩
    have he : b = a := Subtype.ext (by rw [← hl, ← hl, hb, deck])
    exact free _ (by rw [← hb, he])
  have unique (i j : I) (x y : E) (hx : x ∈ S i) (hx' : x ∈ S j) (hy : y ∈ S i) (hy' : τ y ∈ S j) : False := by
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hx'
    obtain ⟨c,hc'⟩ := hy
    obtain ⟨d,hd⟩ := hy'
    have hab : a.val = b.val := by rw [← hl, ← hl, ha, hb]
    have hcd : c.val = d.val := by rw [← hl, ← hl, hc', hd, deck]
    let D := U i ∩ U j
    let z : D := ⟨a.val,a.property,hab.symm ▸ b.property⟩
    let w : D := ⟨c.val,c.property,hcd.symm ▸ d.property⟩
    let f : D → E := fun z => l i ⟨z.val,z.property.1⟩
    let g : D → E := fun z => l j ⟨z.val,z.property.2⟩
    have : PreconnectedSpace D := Subtype.preconnectedSpace (hconn i j)
    have gb : g z = l j b := congrArg (l j) (Subtype.ext hab)
    have gd : g w = l j d := congrArg (l j) (Subtype.ext hcd)
    have he : f = g := hp.eq_of_comp_eq
      ((l i).continuous.comp (continuous_subtype_val.subtype_mk _))
      ((l j).continuous.comp (continuous_subtype_val.subtype_mk _))
      (funext fun t => (hl i ⟨t.val,t.property.1⟩).trans (hl j ⟨t.val,t.property.2⟩).symm) z (ha.trans (gb.trans hb).symm)
    exact free y ((gd.trans hd).symm.trans ((congrFun he w).symm.trans hc'))
  have rev (i) (x : E) (hx : x ∈ S (s i)) : τ x ∈ S i := by
    have hr := he (s i) x hx
    rwa [hs] at hr
  let A : Flag.Data I :=
    { R := fun i j => ∃ x, x ∈ S i ∧ x ∈ S j
      s := s
      ss := hs
      symm := fun _ _ ⟨x,h,k⟩ => ⟨x,k,h⟩
      swap := fun i j => ⟨fun ⟨x,h,k⟩ => ⟨τ x,rev i x h,he j x k⟩,fun ⟨x,h,k⟩ => ⟨τ x,he i x h,rev j x k⟩⟩
      noPair := fun i ⟨x,h,k⟩ => dis i x h (rev i x k) }
  have rank : Flag.RankLE A 1 := by
    intro C hC
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra h
    obtain ⟨⟨x,h₁,h₂⟩,⟨y,h₃,h₄⟩⟩ := hC a ha b hb h
    exact unique _ _ _ _ h₁ h₂ h₃ (rev b y h₄)
  simpa using Flag.open_bound A hi S so hc he (fun _ _ x h k => ⟨x,h,k⟩) Nat.zero_lt_one rank

variable [Fintype G]
omit [Fintype G] in
def action (hp : IsQuotientCoveringMap p G) (t : G) : C(E,E) :=
  ⟨fun x => t • x,hp.continuous_const_smul t⟩

theorem principal [Fintype I] [Nonempty I] [NormalSpace E] (hp : IsQuotientCoveringMap p G)
    (t : G) (ht : t*t = 1) (ht' : t ≠ 1)
    (U : I → Set B) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (hcont : ∀ i, ContractibleSpace (U i)) (hconn : ∀ i j, IsPreconnected (U i ∩ U j)) :
    index (action hp t) ≤ ↑(4*Real.log ((Fintype.card G : ℝ)*Fintype.card I)^2 : ℝ) := by
  classical
  have : Nontrivial G := nontrivial_of_ne _ _ ht'
  have := hp.isCancelSMul
  have := hp.toContinuousConstSMul
  have hi : Function.Involutive (action hp t) := by intro x; simp [action,← mul_smul,ht]
  have free (x : E) : action hp t x ≠ x := fun h => ht' (IsCancelSMul.right_cancel t 1 x (h.trans (one_smul _ _).symm))
  have avail (i : I) : ∃ a : C(U i,E), ∀ x, p (a x) = x.val := by
    have := hcont i
    exact section_over hp (U i)
  choose a ha using avail
  let W := fun j : G × I => U j.2
  let l : ∀ j, C(W j,E) := fun j => (action hp j.1).comp (a j.2)
  let s := fun j : G × I => (t*j.1,j.2)
  have hs : Function.Involutive s := by intro j; simp [s, ← mul_assoc,ht]
  let e := hs.toPerm s
  have cov (x : E) : ∃ j, x ∈ range (l j) := by
    obtain ⟨i,hh⟩ := hc (p x)
    let z : U i := ⟨p x,hh⟩
    obtain ⟨g,hg⟩ := hp.apply_eq_iff_mem_orbit.mp (show p x = p (a i z) from (ha i z).symm)
    exact ⟨(g,i),z,hg⟩
  have eqv (j) (x) (h : x ∈ range (l j)) : action hp t x ∈ range (l (e j)) := by
    obtain ⟨z,rfl⟩ := h
    exact ⟨z,mul_smul t j.1 (a j.2 z)⟩
  simpa using sections hp.isCoveringMap hi (fun _ => hp.map_smul t) free W (fun _ => ho _) (fun _ _ => hconn _ _)
    l (fun j x => (hp.map_smul j.1).trans (ha j.2 x)) e hs eqv cov
end TopologicalFLM.ConnectedCover
