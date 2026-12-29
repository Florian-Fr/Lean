module

public import TopComb.SkeletonConnectivity.Bridge

/-! # Testing connectivity by locally constant colorings -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes SimpleGraph

theorem constant_of_preconnected {V : Type*} {G : SimpleGraph V} {T : Set V}
    (h : (G.induce T).Preconnected) (c : V → Prop)
    (hc : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → (c x ↔ c y)) {x y : V} (hx : x ∈ T) (hy : y ∈ T) :
    c x ↔ c y := by
  suffices ∀ a b : T, (G.induce T).Reachable a b → (c a.val ↔ c b.val) from
    this _ _ (h ⟨x, hx⟩ ⟨y, hy⟩)
  intro a b hab
  rw [reachable_iff_reflTransGen] at hab
  induction hab with
  | refl => rfl
  | @tail u v _ huv ih => exact ih.trans (hc _ u.2 _ v.2 huv)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P A B : Set E} {r d k m : ℕ} {U : Set (Set E)} {c : Set E → Prop}

/-- A two-coloring constant on all surviving facets of every rank-`r+1` face. -/
def Coherent (P : Set E) (r : ℕ) (U : Set (Set E)) (c : Set E → Prop) : Prop :=
  ∀ A ∈ layer P r \ U, ∀ B ∈ layer P r \ U, Together P r A B → (c A ↔ c B)

/-- After deletion of `U`, locally constant colorings are constant. -/
def Joined (P : Set E) (r : ℕ) (U : Set (Set E)) : Prop :=
  ∀ c, Coherent P r U c → ∀ A ∈ layer P r \ U, ∀ B ∈ layer P r \ U, c A ↔ c B

theorem joined_of_connected (hP : IsPolytope P) (h : (skeleton P k).IsVertexConnected m)
    (hu : U ⊆ layer P (k+1)) (hs : U.ncard < m) : Joined P (k+1) U := by
  let T : Set (layer P (k+1)) := Subtype.val ⁻¹' U
  have hu' := (layer_fin hP _).subset hu
  have hfin : Finite (layer P (k+1)) := layer_fin hP (k+1)
  have ht : T.Finite := T.toFinite
  have ht' : T.ncard ≤ U.ncard := by
    rw [← ncard_image_of_injective T Subtype.val_injective]
    exact ncard_le_ncard (image_preimage_subset _ _) hu'
  have hc := (isVertexConnected_iff.mp h).2 (s := T) (by
    rw [← ht.cast_ncard_eq]
    exact_mod_cast ht'.trans_lt hs)
  intro c he A ha B hb
  exact constant_of_preconnected hc (fun x => c x.val)
    (fun x hx y hy e => he _ ⟨x.2, hx⟩ _ ⟨y.2, hy⟩ e.2)
    (x := ⟨A, ha.1⟩) (y := ⟨B, hb.1⟩) ha.2 hb.2

theorem connected_of_joined (hP : IsPolytope P) (hcard : m < (layer P (k+1)).ncard)
    (h : ∀ U ⊆ layer P (k+1), U.ncard < m → Joined P (k+1) U) :
    (skeleton P k).IsVertexConnected m := by
  have hfin : Finite (layer P (k+1)) := layer_fin hP _
  rw [isVertexConnected_iff]
  constructor
  · rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]
    exact_mod_cast Nat.succ_le_of_lt hcard
  intro T ht a b
  let U := Subtype.val '' T
  have hu : U ⊆ layer P (k+1) := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hs : U.ncard < m := by
    rw [← T.toFinite.cast_ncard_eq] at ht
    rw [show U = _ from rfl, ncard_image_of_injective _ Subtype.val_injective]
    exact_mod_cast ht
  let H := (skeleton P k).induce Tᶜ
  let c := fun A => ∃ x : ↥(Tᶜ : Set (layer P (k+1))), x.val.val = A ∧ H.Reachable a x
  have he (x : ↥(Tᶜ : Set (layer P (k+1)))) : x.val.val ∈ layer P (k+1) \ U :=
    ⟨x.val.2, by
      rintro ⟨z, hz, e⟩
      exact x.2 (Subtype.val_injective e ▸ hz)⟩
  have step (A) (_ : A ∈ layer P (k+1) \ U) (B) (hb : B ∈ layer P (k+1) \ U)
      (hab : Together P (k+1) A B) : c A → c B := by
    rintro ⟨x, rfl, hx⟩
    let y : ↥(Tᶜ : Set (layer P (k+1))) :=
      ⟨⟨B, hb.1⟩, fun h => hb.2 ⟨⟨B,hb.1⟩, h, rfl⟩⟩
    refine ⟨y, rfl, ?_⟩
    rcases eq_or_ne x.val y.val with h | h
    · exact Subtype.ext h ▸ hx
    exact hx.trans (Adj.reachable (show H.Adj x y from ⟨h, hab⟩))
  have hc : Coherent P (k+1) U c := by
    rintro A ha B hb ⟨F, hf, hA, hB⟩
    exact ⟨step _ ha _ hb ⟨F, hf, hA, hB⟩, step _ hb _ ha ⟨F, hf, hB, hA⟩⟩
  obtain ⟨x, hx, hax⟩ := (h _ hu hs _ hc _ (he a) _ (he b)).mp ⟨a, rfl, .refl _⟩
  exact (show x = b from Subtype.ext (Subtype.ext hx)) ▸ hax

end TopComb.SkeletonConnectivity
