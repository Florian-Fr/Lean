module

public import TopComb.FlagPseudomanifolds.Connectivity
public import TopComb.FlagPseudomanifolds.Crossing

/-! # Connectivity by induction over vertex links

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

open Pseudomanifold BannerComplexes
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {n d : ℕ} {T S : Finset ι}

theorem normal_data (hn : 1 ≤ n) (hk : IsNormalPseudomanifold K n) (hf : K.IsFlag) :
    ClosedFlag K (n+1) :=
  closedFlag hn hk.isWeakPseudomanifold
    (isClosedWeakPseudomanifold_iff.mp hk.isClosedWeakPseudomanifold).2
    (ne_bot_of_isConnectedComplex hk.isConnectedComplex) hf

theorem noCut_step {m q : ℕ} (hm : 2 ≤ m) (hq : 1 ≤ q)
    (hk : IsNormalPseudomanifold K (m+q-1)) (hf : K.IsFlag)
    (ih : ∀ x, {x} ∈ K → NoCut (link K {x}) (m-1) q) : NoCut K m q := by
  have h : ClosedFlag K (m+q) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m+q)] using normal_data (by omega) hk hf
  intro F hF hc c he
  have hs (x) (hx : Light F m q x) (s) (hs : Node K m F s) (hxs : x ∈ s) :
      Label K m F c x ↔ c s :=
    light_star hm hF he hx (ih x (vertex_of_mem hs.1 hxs)) hs hxs
  obtain ⟨H,hH,hl,hh⟩ := cover (K := K) hm hq hF hc (Label K m F c)
    (fun x y hx _ hx' hy' hxy => crossing h hm he hx' hy' hxy (hs x hx))
  have hout (s) (hs' : Node K m F s) :
      ∃ x ∉ H, {x} ∈ K ∧ (Label K m F c x ↔ c s) := by
    obtain ⟨x,hxs,hx⟩ := exists_light hm hF hc hs'
    have hxK := vertex_of_mem hs'.1 hxs
    by_cases hxh : x ∈ H
    · obtain ⟨t,ht,hxt,y,hyt,hy⟩ := escape h hm hH hxK hxh hx
      exact ⟨y,hy,vertex_of_mem ht.1 hyt, (hs y (hl y hy) t ht hyt).trans
        ((hs x hx t ht hxt).symm.trans (hs x hx s hs' hxs))⟩
    exact ⟨x,hxh,hxK,hs x hx s hs' hxs⟩
  intro s t hs' ht'
  obtain ⟨x,hx,hx',hx''⟩ := hout s hs'
  obtain ⟨y,hy,hy',hy''⟩ := hout t ht'
  exact hx''.symm.trans ((propagate (by omega) hk hf (by omega) _ hh hx' hy' hx hy).trans hy'')

theorem noCut_normal {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hk : IsNormalPseudomanifold K (m+q-1)) (hf : K.IsFlag) : NoCut K m q := by
  induction m generalizing K with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      rw [show 0+1+q-1=q by omega] at hk
      exact noCut_one hq hk hf
    apply noCut_step (by omega) hq hk hf
    intro x hx
    rw [Nat.succ_sub_one]
    apply ih (by omega) _ (flag_link hf hx)
    have h' := hk.link_singleton (by omega) hx
    rwa [show m+1+q-1-1=m+q-1 by omega] at h'

end TopComb.FlagPseudomanifolds
