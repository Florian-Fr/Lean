module

public import TopComb.Corridor.Track

/-! # Longest corridors use all vertices, arXiv:1603.06238, §3 -/

@[expose] public section
noncomputable section
namespace TopComb.Corridor
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {d L i j : ℕ} {F : ℕ → Finset V} {a b : ℕ → V}

theorem Gates.shared (g : Gates F L a b) (h : Path F d L) (hij : i < j) (hj : j ≤ L)
    {R} (hi : R ⊆ F i) (hk : R ⊆ F j) (hc : #R + 1 = d) :
    i+1 = j ∧ R = (F i).erase (b i) := by
  obtain ⟨x,hx,he⟩ := exists_eq_insert_iff.mpr
    ⟨hi,hc.trans (h.size _ (hij.le.trans hj)).symm⟩
  have hh : Touch (F i) (F j) := touch_of_subset (a := x)
    (by rw [← he]; simp) (by rw [h.size j hj,h.size _ (by omega)])
    (by rw [← he,erase_insert hx]; exact hk)
  have ht : i+1 = j := by
    by_contra hn
    exact h.far i j (by omega) hj hh
  subst j
  have h₁ := g.last i (by omega)
  refine ⟨rfl, common (h.step i hj).1 (by rw [h.size i (by omega),h.size _ hj])
    (erase_subset _ _) (by rw [g.link i hj]; exact erase_subset ..) (card_erase_add_one h₁)
    hi hk ?_⟩
  have ht := card_erase_add_one h₁
  rw [h.size i (by omega)] at ht
  omega

theorem Gates.left (g : Gates F L a b) (h : Path F d L) (hi : i ≤ L)
    (hs : (F 0).erase (a 0) ⊆ F i) : i = 0 := by
  by_contra hn
  obtain ⟨_,he⟩ := g.shared h (Nat.pos_of_ne_zero hn) hi (erase_subset ..) hs
    ((card_erase_add_one (g.first 0 (by omega))).trans (h.size 0 (by omega)))
  exact g.ne _ (by omega) ((F 0).erase_injOn (g.first 0 (by omega)) (g.last 0 (by omega)) he)

theorem Gates.right (g : Gates F L a b) (h : Path F d L) (hi : i ≤ L)
    (hs : (F L).erase (b L) ⊆ F i) : i = L := by
  by_contra hn
  obtain ⟨he,hR⟩ := g.shared h (lt_of_le_of_ne hi hn) le_rfl hs (erase_subset ..)
    ((card_erase_add_one (g.last L le_rfl)).trans (h.size L le_rfl))
  rw [g.link i (by omega), he] at hR
  exact g.ne L le_rfl ((F L).erase_injOn (g.first L le_rfl) (g.last L le_rfl) hR.symm)

private theorem extend (h : Path F d L) (hd : 2 ≤ d) (v : V) (hv : ∀ i ≤ L, v ∉ F i) :
    ∃ G : ℕ → Finset V, Path G d (L+1) := by
  obtain ⟨a,b,g⟩ := h.gates hd
  let R := (F L).erase (b L)
  have hn : v ∉ R := fun hv' => hv L le_rfl (mem_of_mem_erase hv')
  let G (i : ℕ) := if i ≤ L then F i else insert v R
  have ge (i) (hi : i ≤ L) : G i = F i := by simp [G, hi]
  have gl : G (L+1) = insert v R := by simp [G]
  refine ⟨G, fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩
  · rcases Nat.eq_or_lt_of_le hi with rfl|hlt
    · rw [gl,card_insert_of_notMem hn]
      exact (card_erase_add_one (g.last L le_rfl)).trans (h.size L le_rfl)
    rw [ge i (by omega), h.size i (by omega)]
  · rcases (show i ≤ L by omega).eq_or_lt with rfl|hlt
    · rw [ge _ le_rfl,gl]
      exact ⟨fun he => hv _ le_rfl (he ▸ mem_insert_self ..),_,g.last _ le_rfl,
        v,mem_insert_self ..,(erase_insert hn).symm⟩
    rw [ge i hlt.le,ge _ hlt]
    exact h.step i hlt
  · rw [ge i (by omega)]
    rcases Nat.eq_or_lt_of_le hj with rfl|hlt
    · rw [gl]
      rintro ⟨x,hx,y,hy,he⟩
      have hy' : v = y := by
        by_contra hne
        exact hv i (by omega) (mem_of_mem_erase (he.symm ▸
          mem_erase.mpr ⟨hne,mem_insert_self ..⟩ : v ∈ (F i).erase x))
      subst y
      rw [erase_insert hn] at he
      have := g.right h (i := i) (by omega) (by change R ⊆ F i; rw [← he]; exact erase_subset ..)
      omega
    rw [ge j (by omega)]
    exact h.far i j hij (by omega)

/-- Extension to a corridor whose facets use every vertex of the ground set. -/
theorem full [Fintype V] (h : Path F d L) (hd : 2 ≤ d) :
    ∃ (m : ℕ) (G : ℕ → Finset V), L ≤ m ∧ Path G d m ∧ ∀ v, ∃ i ≤ m, v ∈ G i := by
  classical
  let S := {m | ∃ G : ℕ → Finset V, Path G d m}
  have hb : BddAbove S := by
    refine ⟨Fintype.card (Finset V), ?_⟩
    rintro m ⟨G,hG⟩
    have hi : Function.Injective (fun i : Fin (m+1) => G i.val) := fun i j he =>
      Fin.ext (hG.inj (by omega) (by omega) (by omega) he)
    have := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin] at this
    exact (Nat.le_succ _).trans this
  obtain ⟨G,hG⟩ := Nat.sSup_mem (s := S) ⟨L,F,h⟩ hb
  refine ⟨_,G,le_csSup hb ⟨F,h⟩,hG,fun v => ?_⟩
  by_contra! hv
  exact (Nat.not_succ_le_self _) (le_csSup hb (extend hG hd v hv))

end TopComb.Corridor
