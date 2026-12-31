import RandomThresholds.LocalGlobalLocalDensityCompression
import RandomThresholds.TopologyMod2Fill
import RandomThresholds.LowerChartFill

/-! Sharp face-count budget for a genuinely null chart word. The
minimum mod-two filling is taken among chains supported on actual
chart-face images, so its kernel-free support has no more faces than
edges. No assumption of global mod-two nullity suffices for the
preceding genuine chart-nullity construction. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RandomThresholds.TriComplex
open Finset
noncomputable section
variable {V E F W D H : Type} {X : TriComplex V E F} {Y : TriComplex W D H}
variable [Fintype W] [Fintype D] [Fintype H] [DecidableEq W] [DecidableEq D] [DecidableEq H]
noncomputable local instance (P : Set H) : Fintype P := Fintype.ofFinite _
noncomputable local instance (P : Set H) : Fintype (Y.SupportEdge P) := Fintype.ofFinite _

/-- A minimum supported filling, with allowed face family Z.
Toggling a cycle of its support cannot introduce any forbidden face. -/
def IsMinimumSupportedFill (Z : Set H) (z : D→ZMod 2) (x : H→ZMod 2) : Prop :=
  Y.boundary2 x = z ∧ (∀ f ∉ Z, x f=0) ∧
    ∀ y : H→ZMod 2, Y.boundary2 y=z → (∀ f∉Z, y f=0) →
      (univ.filter (fun f => x f≠0)).card ≤ (univ.filter (fun f => y f≠0)).card

theorem exists_minimum_supported_fill (Z : Set H) (z : D→ZMod 2)
    (h : ∃ x : H→ZMod 2, Y.boundary2 x=z ∧ ∀ f∉Z, x f=0) :
    ∃ x, IsMinimumSupportedFill (Y:=Y) Z z x := by
  classical
  obtain ⟨w,hw,hws⟩ := h
  let P (n : ℕ) : Prop := ∃ x : H→ZMod 2, Y.boundary2 x=z ∧ (∀ f∉Z,x f=0) ∧
    (univ.filter (fun f => x f≠0)).card=n
  have hn : ∃ n, P n := ⟨_,w,hw,hws,rfl⟩
  obtain ⟨x,hx,hxs,hcard⟩ := Nat.find_spec hn
  refine ⟨x,hx,hxs,?_⟩
  intro y hy hys
  rw [hcard]
  exact Nat.find_min' hn ⟨y,hy,hys,rfl⟩

theorem minimum_supported_fill_kernel (Z : Set H) (z : D→ZMod 2) (x : H→ZMod 2)
    (h : IsMinimumSupportedFill (Y:=Y) Z z x) :
    ((Y.supportComplex {f | x f≠0}).boundary2 (K:=ZMod 2)).ker = ⊥ := by
  classical
  let P : Set H := {f | x f≠0}
  apply le_antisymm _ bot_le
  intro w hw
  change w = 0
  let y := extendMod2Support P w
  have hy : Y.boundary2 (K:=ZMod 2) y = 0 :=
    Y.extendMod2Support_cycle P ⟨w,hw⟩
  by_contra hn
  obtain ⟨f,hf⟩ : ∃ f : P, w f≠0 := by
    by_contra! he
    exact hn (funext he)
  have hnew : Y.boundary2 (K:=ZMod 2) (x+y) = z := by rw [map_add,h.1,hy,add_zero]
  have hsub : univ.filter (fun g : H => (x+y) g≠0) ⊆ univ.filter (fun g : H => x g≠0) := by
    intro g hg
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro hg0
    have : g∉P := fun hg => hg hg0
    exact (mem_filter.mp hg).2 (by simp [y,extendMod2Support,this,hg0])
  have hnot : f.1 ∉ univ.filter (fun g : H => (x+y) g≠0) := by
    have hx1 : x f.1 = 1 := mod2_nonzero_one _ f.2
    have hw1 : w f = 1 := mod2_nonzero_one _ hf
    have hsum : (x+y) f.1 = 0 := by
      change x f.1+extendMod2Support P w f.1=0
      simp only [hx1,extendMod2Support,f.2,dite_true,hw1]
      decide
    exact fun hm => (mem_filter.mp hm).2 hsum
  have hstrict : univ.filter (fun g : H => (x+y) g≠0) ⊂ univ.filter (fun g : H => x g≠0) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => hnot (he ▸ mem_filter.mpr ⟨mem_univ _,f.2⟩)⟩
  have hsupp : ∀ f∉Z, (x+y) f=0 := by
    intro f hf
    by_contra hh
    exact (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ _,hh⟩))).2 (h.2.1 f hf)
  exact (not_lt_of_ge (h.2.2 (x+y) hnew hsupp)) (card_lt_card hstrict)

theorem minimum_supported_fill_card_le_edges (Z : Set H) (z : D→ZMod 2) (x : H→ZMod 2)
    (h : IsMinimumSupportedFill (Y:=Y) Z z x) :
    (univ.filter (fun f : H => x f≠0)).card ≤ Nat.card (Y.SupportEdge {f | x f≠0}) := by
  classical
  let P : Set H := {f | x f≠0}
  let T := Y.supportComplex P
  have hk := minimum_supported_fill_kernel Z z x h
  have hr := LinearMap.finrank_range_add_finrank_ker (T.boundary2 (K:=ZMod 2))
  change (T.boundary2 (K:=ZMod 2)).ker = ⊥ at hk
  rw [hk,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card] at hr
  have hdim := Submodule.finrank_le (T.boundary2 (K:=ZMod 2)).range
  rw [Module.finrank_fintype_fun_eq_card,hr] at hdim
  rw [Nat.card_eq_fintype_card]
  have hp : (univ.filter (fun f : H => x f≠0)).card = Fintype.card P := by
    let e : P ≃ (univ.filter (fun f : H => x f≠0) : Finset H) :=
      ⟨fun f => ⟨f.1,mem_filter.mpr ⟨mem_univ _,f.2⟩⟩,
        fun f => ⟨f.1,(mem_filter.mp f.2).2⟩,fun _ => rfl,fun _ => rfl⟩
    rw [Fintype.card_congr e,Fintype.card_coe]
  exact hp.trans_le hdim

theorem CellMap.smallFill_of_chart_word_edge_count [Fintype E] (g : X.CellMap Y)
    {m : ℕ} (A : Y.ActualCycle m) {a : V} {w : List (Dart E)}
    (hw : X.PathRel a a w []) (hproj : w.map g.dart=List.ofFn A.darts)
    {N : ℕ} (hN : Nat.card E≤N) : A.SmallFill Y N := by
  classical
  obtain ⟨z,hz,hs⟩ := g.project_mod2_supported hw
  have hz' : Y.boundary2 z = Y.mod2WordChain (List.ofFn A.darts) := by simpa [hproj] using hz
  obtain ⟨x,hx⟩ := exists_minimum_supported_fill (Y:=Y) (Set.range g.face) _ ⟨z,hz',hs⟩
  have surj (e : Y.SupportEdge {f | x f≠0}) : ∃ d : E, g.edge d=e.1 := by
    obtain ⟨f,hf,i,hi⟩ := e.2
    have hr : f∈Set.range g.face := by
      by_contra hn
      exact hf (hx.2.1 f hn)
    obtain ⟨k,rfl⟩ := hr
    refine ⟨(X.boundary k i).1,?_⟩
    exact (congrArg Prod.fst (g.boundary_comm k i)).symm.trans hi
  let lift : Y.SupportEdge {f | x f≠0}→E := fun e => Classical.choose (surj e)
  have hinj : Function.Injective lift := by
    intro e f he
    exact Subtype.ext ((Classical.choose_spec (surj e)).symm.trans
      ((congrArg g.edge he).trans (Classical.choose_spec (surj f))))
  exact ⟨x,hx.1,(minimum_supported_fill_card_le_edges _ _ _ hx).trans
    ((Nat.card_le_card_of_injective lift hinj).trans hN)⟩

end
#print axioms minimum_supported_fill_kernel
#print axioms minimum_supported_fill_card_le_edges
#print axioms CellMap.smallFill_of_chart_word_edge_count
end RandomThresholds.TriComplex
