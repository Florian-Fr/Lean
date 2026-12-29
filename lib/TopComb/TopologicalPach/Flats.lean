module

public import TopComb.TopologicalPach.Packing
public import TopComb.TopologicalPach.Carrier
import TauCeti.Order.Chain

/-! # Blocking hyperplanes, following §3 of arXiv:1610.05053 -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach
open Finset TauCeti

variable {P : Type} [SemilatticeSup P] [BoundedOrder P] {d : ℕ}
  {rk : P → ℕ} (hrk : StrictMono rk) (hb : rk ⊥ = 0) (ht : rk ⊤ = d+1)

include hrk hb ht

/-- A chain of proper nonzero elements has at most `d` members. -/
theorem card_flats {S : Finset P}
    (hr : ∀ L ∈ S, L ≠ ⊥ ∧ L ≠ ⊤) (hc : ∀ L ∈ S, ∀ M ∈ S, L ≤ M ∨ M ≤ L) :
    #S ≤ d := by
  suffices #S ≤ #(Icc 1 d) by simpa using this
  apply card_le_card_of_injOn rk
  · intro L hL
    obtain ⟨h₁, h₂⟩ := hr L hL
    have a := hrk (bot_lt_iff_ne_bot.mpr h₁)
    have b := hrk (lt_top_iff_ne_top.mpr h₂)
    rw [hb] at a
    rw [ht] at b
    exact mem_Icc.mpr ⟨a, Nat.le_of_lt_succ b⟩
  · intro L hL M hM he
    by_contra hn
    rcases hc L hL M hM with h|h
    · exact (hrk (lt_of_le_of_ne h hn)).ne he
    · exact (hrk (lt_of_le_of_ne h (Ne.symm hn))).ne he.symm

variable {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)

/-- The blocking property of Proposition 3.1 in arXiv:1610.05053. Each image
point admits at most `d` vertices meeting every proper principal ideal whose
induced subcomplex has the point in its image. -/
theorem ideal_map [Finite P] (a : V → P) (ha : ∀ v, a v ≠ ⊥) :
    ∃ f : K.Realization → Fin d → ℝ, Continuous f ∧ ∀ u, ∃ T : Finset V, #T ≤ d ∧
      ∀ c : P, c ≠ ⊤ → ∀ x, f x = u →
        (∀ v ∈ x.val.support, a v ≤ c) → ∃ w ∈ T, a w ≤ c := by
  classical
  obtain ⟨e, he⟩ := generic P d
  let L (s : Cell K) := s.val.sup a
  have monoL : Monotone L := fun _ _ h => sup_mono h
  obtain ⟨f, hf, h⟩ := exists_carried K (e ∘ L)
  choose S hn hc hsub hmem using h
  let B (x) := (S x).image L
  have vtx (x) : ∃ v, ∀ M ∈ B x, a v ≤ M := by
    obtain ⟨s, _, hs⟩ := IsChain.exists_isLeast (hc x) (S x).finite_toSet
      (coe_nonempty.mpr (hn x))
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces s.property).1
    refine ⟨v, fun M hM => ?_⟩
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hM
    exact (le_sup hv).trans (monoL (hs ht))
  choose v hv using vtx
  refine ⟨f, hf, fun u => ?_⟩
  let G (x) := f x = u ∧ ∀ M ∈ B x, M ≠ ⊤
  let hits (x : K.Realization) (w : V) := ∃ M ∈ B x, a w ≤ M
  have key (x y) (_ : G x) (_ : G y) (h : ¬ hits y (v x)) : Disjoint (B x) (B y) :=
    disjoint_left.mpr fun M hx hy => h ⟨M, hy, hv x M hx⟩
  have le (x) (hx : G x) : #(B x) ≤ d := by
    apply card_flats hrk hb ht
    · refine fun M hM => ⟨fun heq => ?_, hx.2 M hM⟩
      exact ha (v x) (bot_unique (heq ▸ hv x M hM))
    · intro M hM N hN
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hM
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hN
      exact ((hc x).total hs ht).imp (fun h => monoL h) (fun h => monoL h)
  obtain ⟨T, hT, hit⟩ := exists_blocking (d := d) G B hits v key
    (fun g hg hd => he u (B ∘ g) hd (fun i => le _ (hg i)) fun i => by
      rw [← (hg i).1]
      simpa [B, Set.image_image] using hmem (g i))
  refine ⟨T, hT, fun c hne x hx hzero => ?_⟩
  have aux (M) (hM : M ∈ B x) : M ≤ c := by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hM
    exact Finset.sup_le fun w hw => hzero w (hsub x s hs hw)
  obtain ⟨w, hw, M, hM, hmw⟩ := hit x ⟨hx, fun M hM htop =>
    hne (top_unique (htop ▸ aux M hM))⟩
  exact ⟨w, hw, hmw.trans (aux M hM)⟩

end TopComb.TopologicalPach
