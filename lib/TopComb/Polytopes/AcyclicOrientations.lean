module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Order.WellFounded

/-!
# Acyclic orientations and their sinks

An orientation of a graph `G` is a relation `O` such that `O u v` holds if the edge between `u` and
`v` is directed from `u` to `v`. It is acyclic if there is no directed cycle. A sink of `O` on a set
`S` of vertices is a vertex of `S` without edges that lead to other vertices of `S`.

* `TopComb.Polytopes.IsAcyclicOrientation.exists_isSink`: from every vertex of a finite set `S` a
  directed path in `S` leads to a sink on `S`.
* `TopComb.Polytopes.isAcyclicOrientation_ofLabeling`: a labeling of the vertices with distinct
  values gives an acyclic orientation. Every edge is directed to the end with the larger value.
* `TopComb.Polytopes.IsAcyclicOrientation.exists_two_sinks`: **the lemma on two sinks**. Let `𝒮` be
  a family of subsets of a connected set `H` such that for every vertex `a` of `H` any two
  neighbors of `a` in `H` belong together with `a` to a member of `𝒮`. If an acyclic orientation has
  two sinks on `H`, then it has two sinks on a member of `𝒮`.

## References

* M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple polytope*, arXiv:math/0012204.
-/

@[expose] public section

open Set Relation

namespace TopComb.Polytopes

variable {V : Type*} {G : SimpleGraph V} {O : V → V → Prop} {S H : Set V} {v w : V}

/-- An acyclic orientation of a graph: `O u v` means that there is an edge that is directed from `u`
to `v`. -/
structure IsAcyclicOrientation (G : SimpleGraph V) (O : V → V → Prop) : Prop where
  /-- Every edge has a direction, and only edges have one. -/
  adj_iff : ∀ u v, G.Adj u v ↔ O u v ∨ O v u
  /-- There are no directed cycles. -/
  acyclic : ∀ v, ¬TransGen O v v

/-- The vertex `v` is a sink of the orientation `O` on the set `S`. -/
def IsSink (O : V → V → Prop) (S : Set V) (v : V) : Prop := v ∈ S ∧ ∀ w ∈ S, ¬O v w

/-- The set of the vertices with an edge that is directed to `v`. -/
def inNeighbors (O : V → V → Prop) (v : V) : Set V := {w | O w v}

namespace IsAcyclicOrientation

theorem asymm (h : IsAcyclicOrientation G O) (hvw : O v w) : ¬O w v := fun hwv =>
  h.acyclic v (.tail (.single hvw) hwv)

theorem inNeighbors_subset (h : IsAcyclicOrientation G O) (v : V) :
    inNeighbors O v ⊆ G.neighborSet v := fun w hw => (h.adj_iff v w).mpr (.inr hw)

/-- In a finite graph there are no infinite directed paths. -/
theorem wellFounded [Finite V] (h : IsAcyclicOrientation G O) :
    WellFounded fun a b => TransGen O b a :=
  have : IsTrans V fun a b => TransGen O b a := ⟨fun _ _ _ h₁ h₂ => h₂.trans h₁⟩
  have : Std.Irrefl fun a b => TransGen O b a := ⟨h.acyclic⟩
  Finite.wellFounded_of_trans_of_irrefl _

/-- **Sinks of acyclic orientations**: from every vertex of `S` a directed path in `S` leads to a
sink on `S`. -/
theorem exists_isSink [Finite V] (h : IsAcyclicOrientation G O) (hv : v ∈ S) :
    ∃ t, IsSink O S t ∧ ReflTransGen (fun a b => O a b ∧ b ∈ S) v t := by
  induction v using h.wellFounded.induction with
  | _ v ih =>
    by_cases hs : ∀ w ∈ S, ¬O v w
    · exact ⟨v, ⟨hv, hs⟩, .refl⟩
    · push Not at hs
      obtain ⟨w, hw, hvw⟩ := hs
      obtain ⟨t, ht, hwt⟩ := ih w (.single hvw) hw
      exact ⟨t, ht, .head ⟨hvw, hw⟩ hwt⟩

/-- The neighbors of a sink on `S` that belong to `S` are in-neighbors. -/
theorem neighborSet_inter_subset (h : IsAcyclicOrientation G O) (hv : IsSink O S v) :
    G.neighborSet v ∩ S ⊆ inNeighbors O v := fun w hw =>
  ((h.adj_iff v w).mp hw.1).resolve_left (hv.2 w hw.2)

/-- **The lemma on two sinks.** Let `𝒮` be a family of sets of vertices such that for every vertex
`a` of `H` any two neighbors of `a` in `H` belong together with `a` to a member of `𝒮` that is
contained in `H`. If `H` is connected and an acyclic orientation has two sinks on `H`, then it has
two sinks on a member of `𝒮` that is contained in `H`. -/
theorem exists_two_sinks [Finite V] (h : IsAcyclicOrientation G O) {𝒮 : Set (Set V)}
    (hconn : (G.induce H).Preconnected)
    (h𝒮 : ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, G.Adj a b → G.Adj a c → b ≠ c →
      ∃ F ∈ 𝒮, F ⊆ H ∧ a ∈ F ∧ b ∈ F ∧ c ∈ F)
    {t₁ t₂ : V} (ht₁ : IsSink O H t₁) (ht₂ : IsSink O H t₂) (ht : t₁ ≠ t₂) :
    ∃ F ∈ 𝒮, F ⊆ H ∧ ∃ s₁ s₂, IsSink O F s₁ ∧ IsSink O F s₂ ∧ s₁ ≠ s₂ := by
  set R : V → V → Prop := fun a b => O a b ∧ b ∈ H with hR
  -- a vertex from which two sinks can be reached
  obtain ⟨a₀, ha₀, x, y, hx, hy, hxy, hax, hay⟩ : ∃ a ∈ H, ∃ x y, IsSink O H x ∧ IsSink O H y ∧
      x ≠ y ∧ ReflTransGen R a x ∧ ReflTransGen R a y := by
    by_contra! hcon
    have key : ∀ (a b : H), (G.induce H).Walk a b → ReflTransGen R a t₁ →
        ReflTransGen R b t₁ := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons u v _ huv _ ih =>
        refine fun hu => ih ?_
        rcases (h.adj_iff u v).mp huv with hO | hO
        · obtain ⟨t, ht', hvt⟩ := h.exists_isSink v.2
          by_cases htt : t = t₁
          · exact htt ▸ hvt
          · exact absurd hu (hcon u u.2 t t₁ ht' ht₁ htt (.head ⟨hO, v.2⟩ hvt))
        · exact .head ⟨hO, u.2⟩ hu
    obtain ⟨p⟩ := hconn ⟨t₁, ht₁.1⟩ ⟨t₂, ht₂.1⟩
    exact hcon t₂ ht₂.1 t₁ t₂ ht₁ ht₂ ht (key _ _ p .refl) .refl
  -- the last such vertex on a directed path
  obtain ⟨a, ⟨ha, x, y, hx, hy, hxy, hax, hay⟩, hmin⟩ := h.wellFounded.has_min
    {a | a ∈ H ∧ ∃ x y, IsSink O H x ∧ IsSink O H y ∧ x ≠ y ∧ ReflTransGen R a x ∧
      ReflTransGen R a y} ⟨a₀, ha₀, x, y, hx, hy, hxy, hax, hay⟩
  have huniq : ∀ b, R a b → ∀ s t, IsSink O H s → IsSink O H t → ReflTransGen R b s →
      ReflTransGen R b t → s = t := fun b hb s t hs ht hbs hbt => by
    by_contra hst
    exact hmin b ⟨hb.2, s, t, hs, ht, hst, hbs, hbt⟩ (.single hb.1)
  have hstep : ∀ x y, IsSink O H x → IsSink O H y → x ≠ y → ReflTransGen R a x →
      ReflTransGen R a y → ∃ b, R a b ∧ ReflTransGen R b x := by
    intro x y hx hy hxy hax hay
    rcases ReflTransGen.cases_head hax with rfl | h'
    · rcases ReflTransGen.cases_head hay with h'' | ⟨c, hc, -⟩
      · exact absurd h'' hxy
      · exact absurd hc.1 (hx.2 c hc.2)
    · exact h'
  obtain ⟨b, hab, hbx⟩ := hstep x y hx hy hxy hax hay
  obtain ⟨c, hac, hcy⟩ := hstep y x hy hx hxy.symm hay hax
  have hbc : b ≠ c := fun hbc => hxy (huniq b hab x y hx hy hbx (hbc ▸ hcy))
  obtain ⟨F, hF, hFH, -, hbF, hcF⟩ := h𝒮 a ha b hab.2 c hac.2 ((h.adj_iff a b).mpr (.inl hab.1))
    ((h.adj_iff a c).mpr (.inl hac.1)) hbc
  obtain ⟨s₁, hs₁, hbs₁⟩ := h.exists_isSink hbF
  obtain ⟨s₂, hs₂, hcs₂⟩ := h.exists_isSink hcF
  have hmono : ∀ u w, ReflTransGen (fun a b => O a b ∧ b ∈ F) u w → ReflTransGen R u w :=
    fun u w => ReflTransGen.mono (fun a b (h' : O a b ∧ b ∈ F) => (⟨h'.1, hFH h'.2⟩ : R a b)) u w
  refine ⟨F, hF, hFH, s₁, s₂, hs₁, hs₂, ?_⟩
  rintro rfl
  obtain ⟨t, ht, hst⟩ := h.exists_isSink (hFH hs₁.1)
  exact hxy ((huniq b hab x t hx ht hbx ((hmono _ _ hbs₁).trans hst)).trans
    (huniq c hac t y ht hy ((hmono _ _ hcs₂).trans hst) hcy))

end IsAcyclicOrientation

/-- The orientation of the graph `G` that is induced by a labeling: every edge is directed to the
end with the larger value. -/
def orientationOfLabeling (G : SimpleGraph V) (l : V → ℝ) (u v : V) : Prop := G.Adj u v ∧ l u < l v

/-- **Orientations from labelings**: a labeling of the vertices with distinct values induces an
acyclic orientation. -/
theorem isAcyclicOrientation_ofLabeling (G : SimpleGraph V) {l : V → ℝ}
    (hl : Function.Injective l) : IsAcyclicOrientation G (orientationOfLabeling G l) := by
  refine ⟨fun u v => ⟨fun h => ?_, ?_⟩, fun v hv => ?_⟩
  · exact (hl.ne h.ne).lt_or_gt.imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h.symm, h'⟩
  · rintro (h | h)
    exacts [h.1, h.1.symm]
  · have h : ∀ u w, TransGen (orientationOfLabeling G l) u w → l u < l w := fun u w huw => by
      induction huw with
      | single h => exact h.2
      | tail _ h ih => exact ih.trans h.2
    exact lt_irrefl _ (h v v hv)

end TopComb.Polytopes
