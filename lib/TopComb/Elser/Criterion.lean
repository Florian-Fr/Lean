module

public import TopComb.Elser.Marks

/-! # The sign of each marked contribution -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}

theorem side_whole (hx : x ∈ G.v) (hn : 2 ≤ #G.v) : G.Side x (G.drop x).v := by
  refine ⟨hx,card_pos.mp ?_,Subset.refl _,fun _ _ _ h hy =>
    mem_erase.mpr ⟨hy,nb_mem h⟩⟩
  change 0 < #(G.v.erase x)
  rw [card_erase_of_mem hx]
  omega

theorem Graph.Side.flat (h : G.Side x A) : (G.drop x).Flat (G.drop x).e (· ∈ A) := by
  intro e he
  obtain ⟨he,hl,hr⟩ := mem_filter.mp he
  exact ⟨fun h' => h.closed _ h' _ (nb_r he) hr,fun h' => h.closed _ h' _ (nb_l he) hl⟩

theorem cut_zero (hc : G.Conn) (hx : G.Cut x) (U : Finset V) :
    (G.drop x).beta (U ∪ G.nb x) = 0 := by
  unfold Graph.beta
  refine mul_eq_zero_of_right _ (sum_eq_zero fun W _ => ?_)
  split
  next hw =>
    unfold Graph.weight
    refine sum_eq_zero fun D hD => ite_eq_right fun h => ?_
    obtain ⟨y,hy⟩ := h.1
    obtain ⟨A,ha,hy'⟩ := hx.avoid y
    obtain ⟨z,hz,hza⟩ := ha.adj hc
    exact hy' ((h.2.1 z (hw (mem_union_right _ hz)) y hy _ (fun a h =>
      ha.flat a (mem_powerset.mp hD h))).mp hza)
  next => rfl

theorem one_vertex (hc : G.Loopless) (hv : G.v = {x}) : G.beta {x} = 1 := by
  have he : G.e = ∅ := eq_empty_of_forall_notMem fun a h => by
    obtain ⟨hl,hr⟩ := G.ends _ h
    apply hc _ h
    simp [hv] at hl hr
    exact hl.trans hr.symm
  rw [beta_mass]
  have hm := mass_sole (x := x) (G := G) (by simp [hv]) (empty_subset G.e)
  simp [he,hm,hv]

theorem has_edge (hc : G.Conn) (hn : 2 ≤ #G.v) : G.e.Nonempty := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < #G.v)
  obtain ⟨y,hy,_⟩ := (side_whole hx hn).adj hc
  obtain ⟨_,a,ha,_⟩ := mem_filter.mp hy
  exact ⟨a,ha⟩

theorem nb_sub (hl : G.Loopless) (x) : G.nb x ⊆ (G.drop x).v :=
  subset_erase.mpr ⟨filter_subset _ _,nb_not_self hl x⟩

/-- A nonempty marked set has positive signed weight precisely when it meets
every component of every vertex deletion. -/
theorem criterion {G : Graph V E} {U : Finset V}
    (hg : G.Conn) (hl : G.Loopless) (hu : U.Nonempty) (hs : U ⊆ G.v) :
    0 ≤ G.beta U ∧ (0 < G.beta U ↔ G.Hits U) := by
  by_cases hn : 2 ≤ #G.v
  case neg =>
    obtain ⟨x,hx⟩ := hu
    have hv := eq_of_subset_of_card_le (singleton_subset_iff.mpr (hs hx))
      (by rw [card_singleton]; omega)
    have he : U = {x} := eq_of_subset_of_card_le (by rwa [hv]) (by
      rw [card_singleton]; exact card_pos.mpr ⟨x,hx⟩)
    rw [he,one_vertex hl hv.symm]
    refine ⟨by decide,iff_of_true (by decide) ?_⟩
    intro y A ha
    obtain ⟨z,hz⟩ := ha.ne
    have hy := ha.base
    have h := ha.mem hz
    rw [← hv,mem_singleton] at hy h
    exact (ha.out (hy.symm ▸ h ▸ hz)).elim
  obtain ⟨x,hx⟩ := hu
  have hxv := hs hx
  let W := U.erase x
  by_cases hw : W.Nonempty
  case neg =>
    have he : U = {x} := by
      have hz : W = ∅ := not_nonempty_iff_eq_empty.mp hw
      exact (insert_erase hx).symm.trans (by rw [show U.erase x = ∅ from hz]; rfl)
    rw [he,beta_single hxv (has_edge hg hn)]
    refine ⟨le_rfl,iff_of_false (lt_irrefl _) ?_⟩
    intro h
    obtain ⟨z,hz,hz'⟩ := h (side_whole hxv hn)
    exact (mem_erase.mp hz').1 (mem_singleton.mp hz)
  have hsub : W ⊆ G.v := (erase_subset _ _).trans hs
  have hws : W ⊆ (G.drop x).v := subset_erase.mpr ⟨hsub,notMem_erase _ _⟩
  obtain ⟨h₁,h₂⟩ := criterion hg hl hw hsub
  rw [show U = insert x W from (insert_erase hx).symm,beta_insert hxv]
  by_cases hc : (G.drop x).Conn
  · obtain ⟨h₃,h₄⟩ := criterion hc (drop_loopless hl x) (hw.mono subset_union_left)
      (union_subset hws (nb_sub hl x))
    exact ⟨add_nonneg h₁ h₃,fun hsum => by
      by_cases h : 0 < G.beta W
      · exact (h₂.mp h).mono (subset_insert _ _)
      exact hits_lift (h₄.mp (by omega)) hc hw hws,
      fun h => add_pos_of_nonneg_of_pos h₁ (h₄.mpr h.transfer)⟩
  · have hcut : G.Cut x := ⟨hxv,hc⟩
    rw [cut_zero hg hcut,add_zero,h₂]
    exact ⟨h₁,fun h => h.mono (subset_insert _ _),fun h => h.ignore_cut hg hcut⟩
termination_by (#G.v,#U)
decreasing_by
  · exact Prod.Lex.right _ (card_erase_lt_of_mem hx)
  · exact Prod.Lex.left _ _ (card_erase_lt_of_mem hxv)

end TopComb.Elser
