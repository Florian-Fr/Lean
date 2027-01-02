import HananiTutteGenusThree.EmbeddingModel

/-!
# From star data to a minor model

Milestone M6a of the proof of `EmbeddingRotationPrinciple`: the graph-theoretic half of the
approximation. *Star data* of a multigraph `G` in the 1-skeleton of a triangulated surface `K`
assign to every vertex `v` of `G` a connected set `N v` of vertices of `K` and to every edge `e`
a connected set `Ne e`, such that

* `N v` and `Ne e` meet whenever `v` is an end of `e`;
* the sets of different vertices, of different edges, and of a vertex and an edge not incident
  to it, are disjoint.

(In the approximation, `N v` and `Ne e` are the vertices of `K` whose open stars meet a small
neighbourhood of the image of `v`, respectively of the middle part of `e`.)

From star data we build a minor model (`hasRotationOfGenusLEWith_of_starData`): for every edge
`e` with a chosen direction from `u` to `v`, the part `R e` of `Ne e` reachable from `N u`
without entering `N v` is added to the branch set of `u`, and an edge of `K` from `R e` to `N v`
realizes `e` (`exists_bridge`). Each branch set `Y u` is spanned by an ordered forest list grown
from a root (`exists_forestList`).
-/

namespace HananiTutteGenusThree.Embedding

open TopComb.TriangulatedSurfaces TopComb.Pseudomanifold PreAbstractSimplicialComplex

set_option linter.unusedSectionVars false

variable {X : Type} [Fintype X] [DecidableEq X] {K : PreAbstractSimplicialComplex X}

/-! ### Reachability inside a set -/

/-- `a` and `b` are joined by an edge of `K`. -/
def Adj (K : PreAbstractSimplicialComplex X) (a b : X) : Prop :=
  a ≠ b ∧ ({a, b} : Finset X) ∈ K

theorem Adj.symm {a b : X} (h : Adj K a b) : Adj K b a :=
  ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩

/-- `x` and `y` are joined by a path of edges of `K` inside `S`. -/
def Reach (K : PreAbstractSimplicialComplex X) (S : Set X) (x y : X) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adj K a b) x y

theorem Reach.mono {S T : Set X} (hST : S ⊆ T) {x y : X} (h : Reach K S x y) :
    Reach K T x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h' ih => exact ih.tail ⟨hST h'.1, hST h'.2.1, h'.2.2⟩

/-- A path from inside `S` to outside `S` has an edge leaving `S`. -/
theorem Reach.exists_exit {S T : Set X} {x y : X} (h : Reach K T x y) (hx : x ∈ S)
    (hy : y ∉ S) : ∃ a b, a ∈ S ∧ b ∉ S ∧ a ∈ T ∧ b ∈ T ∧ Adj K a b := by
  induction h with
  | refl => exact absurd hx hy
  | tail _ hzy ih =>
    rename_i z _ _
    by_cases hz : z ∈ S
    · exact ⟨z, _, hz, hy, hzy.1, hzy.2.1, hzy.2.2⟩
    · exact ih hz

/-! ### Bridges -/

/-- **Bridges.** Let `C` be connected and meet `A` and `B`, with `A, B` disjoint. The part `R` of
`C ∖ B` reachable from `A ∩ C` inside `C ∖ B` contains `A ∩ C`, is reachable from `A ∩ C`
inside `R`, and is joined to `B ∩ C` by an edge. -/
theorem exists_bridge (C A B : Set X) (hC : ∀ x ∈ C, ∀ y ∈ C, Reach K C x y) {a₀ b₀ : X}
    (ha₀ : a₀ ∈ A ∩ C) (hb₀ : b₀ ∈ B ∩ C) (hAB : Disjoint A B) :
    ∃ R : Set X, R ⊆ C ∧ Disjoint R B ∧ A ∩ C ⊆ R ∧
      (∀ x ∈ R, ∃ a ∈ A ∩ C, Reach K R a x) ∧ ∃ a ∈ R, ∃ b ∈ B ∩ C, Adj K a b := by
  let R : Set X := {x | x ∈ C ∧ x ∉ B ∧ ∃ a ∈ A ∩ C, Reach K (C \ B) a x}
  have hAR : A ∩ C ⊆ R := fun x hx =>
    ⟨hx.2, fun hb => Set.disjoint_left.1 hAB hx.1 hb, x, hx, Relation.ReflTransGen.refl⟩
  have hreach : ∀ x ∈ R, ∃ a ∈ A ∩ C, Reach K R a x := by
    rintro x ⟨-, -, a, ha, hax⟩
    refine ⟨a, ha, ?_⟩
    induction hax with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
      rename_i b c
      refine ih.tail ⟨⟨hbc.1.1, hbc.1.2, a, ha, hab⟩, ⟨hbc.2.1.1, hbc.2.1.2, a, ha, hab.tail hbc⟩,
        hbc.2.2⟩
  refine ⟨R, fun x hx => hx.1, Set.disjoint_left.2 fun x hx => hx.2.1, hAR, hreach, ?_⟩
  obtain ⟨a, b, haR, hbR, haC, hbC, hab⟩ :=
    (hC a₀ ha₀.2 b₀ hb₀.2).exists_exit (hAR ha₀) (fun h => h.2.1 hb₀.1)
  refine ⟨a, haR, b, ⟨?_, hbC⟩, hab⟩
  by_contra hb
  obtain ⟨-, haB, a', ha', ha'a⟩ := haR
  exact hbR ⟨hbC, hb, a', ha', ha'a.tail ⟨⟨haC, haB⟩, ⟨hbC, hb⟩, hab⟩⟩

/-! ### Ordered forest lists -/

theorem ordered_append_singleton {H W : Type} (α₀ : Equiv.Perm H) (t : H → W) (f : H) :
    ∀ L : List H, Ordered α₀ t (L ++ [f]) ↔
      Ordered α₀ t L ∧ (∀ x ∈ L, t (α₀ x) ≠ t f) ∧ t (α₀ f) ≠ t f := by
  intro L
  induction L with
  | nil => simp [Ordered]
  | cons x L ih =>
    simp only [List.cons_append, Ordered, ih, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append, List.map_nil, not_or, forall_eq_or_imp, List.not_mem_nil, not_false_eq_true,
      and_true]
    tauto

theorem ordered_append {H W : Type} (α₀ : Equiv.Perm H) (t : H → W) (L₂ : List H) :
    ∀ L₁ : List H, Ordered α₀ t (L₁ ++ L₂) ↔
      Ordered α₀ t L₁ ∧ Ordered α₀ t L₂ ∧ ∀ x ∈ L₁, t (α₀ x) ∉ L₂.map t := by
  intro L₁
  induction L₁ with
  | nil => simp [Ordered]
  | cons x L ih =>
    simp only [List.cons_append, Ordered, ih, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append, not_or, forall_eq_or_imp]
    tauto

/-- A forest list spanning a set `Y` from a root `r`: children are the vertices of `Y` other
than `r`, parents come first. -/
structure ForestList (K : PreAbstractSimplicialComplex X) (Y : Finset X) (r : X)
    (L : List (SDart K)) : Prop where
  mem : ∀ f ∈ L, f.1.1 ∈ Y ∧ f.1.2 ∈ Y
  nodup : (L.map fun d : SDart K => d.1.1).Nodup
  child : ∀ f ∈ L, f.1.1 ≠ r
  par : ∀ f ∈ L, f.1.2 = r ∨ f.1.2 ∈ L.map fun d : SDart K => d.1.1
  ord : Ordered (revPerm K) (fun d : SDart K => d.1.1) L

/-- **Growing a spanning forest list** of a set connected from its root. -/
theorem exists_forestList (Y : Finset X) (r : X)
    (hconn : ∀ y ∈ Y, Reach K (Y : Set X) r y) :
    ∃ L, ForestList K Y r L ∧ ∀ y, y ∈ L.map (fun d : SDart K => d.1.1) ↔ y ∈ Y ∧ y ≠ r := by
  classical
  let vis : List (SDart K) → Finset X := fun L => insert r (L.map fun d : SDart K => d.1.1).toFinset
  suffices h : ∀ n, ∀ L, ForestList K Y r L → (Y \ vis L).card = n →
      ∃ L', ForestList K Y r L' ∧ ∀ y, y ∈ L'.map (fun d : SDart K => d.1.1) ↔ y ∈ Y ∧ y ≠ r by
    exact h _ [] ⟨by simp, by simp, by simp, by simp, trivial⟩ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hL hn
    by_cases hdone : Y ⊆ vis L
    · refine ⟨L, hL, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hy
        exact ⟨(hL.mem f hf).1, hL.child f hf⟩
      · have := hdone hy.1
        simp only [vis, Finset.mem_insert, List.mem_toFinset] at this
        exact this.resolve_left hy.2
    · obtain ⟨y, hyY, hyv⟩ := Finset.not_subset.1 hdone
      obtain ⟨a, b, ha, hb, haY, hbY, hab⟩ :=
        (hconn y hyY).exists_exit (S := (vis L : Set X)) (by simp [vis]) (by simpa using hyv)
      have hba := hab.symm
      let f : SDart K := ⟨(b, a), hba.1, hba.2⟩
      have hbv : b ∉ vis L := by simpa using hb
      have hbr : b ≠ r := fun h => hbv (by simp [vis, h])
      have hbL : b ∉ L.map fun d : SDart K => d.1.1 := fun h => hbv (by simp [vis, h])
      have hav : a = r ∨ a ∈ L.map fun d : SDart K => d.1.1 := by
        have : a ∈ vis L := by simpa using ha
        simpa [vis] using this
      have hL' : ForestList K Y r (L ++ [f]) := by
        refine ⟨fun g hg => ?_, ?_, fun g hg => ?_, fun g hg => ?_, ?_⟩
        · rcases List.mem_append.1 hg with hg | hg
          · exact hL.mem g hg
          · rw [List.mem_singleton.1 hg]; exact ⟨hbY, haY⟩
        · rw [List.map_append, List.nodup_append]
          refine ⟨hL.nodup, by simp, ?_⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton]
          intro x hx y hy hxy
          subst hy; subst hxy
          exact hbL hx
        · rcases List.mem_append.1 hg with hg | hg
          · exact hL.child g hg
          · rw [List.mem_singleton.1 hg]; exact hbr
        · rcases List.mem_append.1 hg with hg | hg
          · rcases hL.par g hg with h | h
            · exact Or.inl h
            · exact Or.inr (by simp only [List.map_append, List.mem_append]; exact Or.inl h)
          · rw [List.mem_singleton.1 hg]
            rcases hav with h | h
            · exact Or.inl h
            · exact Or.inr (by simp only [List.map_append, List.mem_append]; exact Or.inl h)
        · rw [ordered_append_singleton]
          refine ⟨hL.ord, fun x hx => ?_, hba.1.symm⟩
          show x.1.2 ≠ b
          intro h
          rcases hL.par x hx with h' | h'
          · exact hbr (h ▸ h')
          · exact hbL (h ▸ h')
      refine ih _ ?_ _ hL' rfl
      rw [← hn]
      apply Finset.card_lt_card
      refine ⟨Finset.sdiff_subset_sdiff subset_rfl ?_, fun hsub => ?_⟩
      · intro z hz
        simp only [vis, Finset.mem_insert, List.mem_toFinset] at hz ⊢
        rcases hz with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [List.map_append, List.mem_append]; exact Or.inl h)
      · have : b ∈ Y \ vis L := Finset.mem_sdiff.2 ⟨hbY, hbv⟩
        have h2 := Finset.mem_sdiff.1 (hsub this)
        apply h2.2
        simp only [vis, Finset.mem_insert, List.mem_toFinset, List.map_append, List.mem_append]
        exact Or.inr (Or.inr (List.mem_map.2 ⟨f, List.mem_singleton_self _, rfl⟩))

/-- An ordered list never contains both darts of an edge. -/
theorem ordered_not_rev {H W : Type} (α₀ : Equiv.Perm H) (hα : ∀ x, α₀ (α₀ x) = x)
    (t : H → W) : ∀ L : List H, Ordered α₀ t L → ∀ f ∈ L, α₀ f ∉ L := by
  intro L
  induction L with
  | nil => intro _ f hf; simp at hf
  | cons x L ih =>
    intro hL f hf hαf
    obtain ⟨hx, hL'⟩ := hL
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hx (List.mem_map_of_mem hαf)
    · rcases List.mem_cons.1 hαf with h | h
      · apply hx
        rw [← h, hα]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem hf)
      · exact ih hL' f hf h

theorem ordered_flatMap {H W V : Type} (α₀ : Equiv.Perm H) (t : H → W) (Lf : V → List H)
    (hord : ∀ v, Ordered α₀ t (Lf v))
    (hsep : ∀ v w, v ≠ w → ∀ x ∈ Lf v, t (α₀ x) ∉ (Lf w).map t) :
    ∀ l : List V, l.Nodup → Ordered α₀ t (l.flatMap Lf) := by
  intro l
  induction l with
  | nil => intro _; trivial
  | cons v l ih =>
    intro hl
    rw [List.flatMap_cons, ordered_append]
    refine ⟨hord v, ih (List.nodup_cons.1 hl).2, fun x hx hmem => ?_⟩
    rw [List.map_flatMap, List.mem_flatMap] at hmem
    obtain ⟨w, hw, hxw⟩ := hmem
    have hvw : v ≠ w := fun h => (List.nodup_cons.1 hl).1 (h ▸ hw)
    exact hsep v w hvw x hx hxw

/-! ### Star data give a minor model -/

variable {D V E : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E]

/-- **Star data give a rotation system of genus at most `g`.** -/
theorem hasRotationOfGenusLEWith_of_starData (hK : IsTriangulatedSurface K)
    (hc : IsConnectedComplex K) (ho : IsOrientable K) (g : ℕ)
    (hχ : K.eulerChar = 2 - 2 * (g : ℤ))
    (rev : D → D) (vertex : D → V) (edge : D → E) (hrr : ∀ d, rev (rev d) = d)
    (hloop : ∀ d, vertex (rev d) ≠ vertex d) (hfib : ∀ d a, edge a = edge d ↔ a = d ∨ a = rev d)
    (hsurj : Function.Surjective edge) (hdeg : ∀ v, 2 ≤ Fintype.card {d // vertex d = v})
    (N : V → Finset X) (Ne : E → Finset X)
    (hNc : ∀ v, ∀ x ∈ N v, ∀ y ∈ N v, Reach K (N v : Set X) x y) (hNn : ∀ v, (N v).Nonempty)
    (hEc : ∀ e, ∀ x ∈ Ne e, ∀ y ∈ Ne e, Reach K (Ne e : Set X) x y)
    (hjun : ∀ d, (N (vertex d) ∩ Ne (edge d)).Nonempty)
    (hVV : ∀ v w, v ≠ w → Disjoint (N v) (N w)) (hEE : ∀ e e', e ≠ e' → Disjoint (Ne e) (Ne e'))
    (hVE : ∀ v e, (∀ d, edge d = e → vertex d ≠ v) → Disjoint (N v) (Ne e))
    (c : ℕ) (κ : V → Fin c) (hκs : Function.Surjective κ)
    (hκe : ∀ d, κ (vertex (rev d)) = κ (vertex d)) :
    HananiTutteGenusThree.Corollary.HasRotationOfGenusLEWith c D V E rev vertex edge g := by
  classical
  obtain ⟨o, ho⟩ := ho
  -- a direction of every edge
  choose de hde using hsurj
  have hedge_rev : ∀ d, edge (rev d) = edge d := fun d => (hfib d (rev d)).2 (Or.inr rfl)
  have hcases : ∀ d, d = de (edge d) ∨ d = rev (de (edge d)) := fun d =>
    (hfib (de (edge d)) d).1 (by rw [hde])
  have hrevne : ∀ d, rev d ≠ d := fun d h => hloop d (by rw [h])
  let tl : E → V := fun e => vertex (de e)
  let hd : E → V := fun e => vertex (rev (de e))
  have hne : ∀ e, tl e ≠ hd e := fun e h => hloop (de e) h.symm
  -- the bridges
  have hbr : ∀ e, ∃ R : Set X, R ⊆ (Ne e : Set X) ∧ Disjoint R (N (hd e) : Set X) ∧
      (N (tl e) : Set X) ∩ Ne e ⊆ R ∧
      (∀ x ∈ R, ∃ a ∈ (N (tl e) : Set X) ∩ Ne e, Reach K R a x) ∧
      ∃ a ∈ R, ∃ b ∈ (N (hd e) : Set X) ∩ Ne e, Adj K a b := by
    intro e
    obtain ⟨a₀, ha₀⟩ := hjun (de e)
    obtain ⟨b₀, hb₀⟩ := hjun (rev (de e))
    rw [hde] at ha₀
    rw [hedge_rev, hde] at hb₀
    rw [Finset.mem_inter] at ha₀ hb₀
    exact exists_bridge (Ne e : Set X) (N (tl e) : Set X) (N (hd e) : Set X) (hEc e)
      ⟨ha₀.1, ha₀.2⟩ ⟨hb₀.1, hb₀.2⟩ (Finset.disjoint_coe.2 (hVV _ _ (hne e)))
  choose R hRC hRB hAR hRr a haR b hb hab using hbr
  -- the branch sets
  let Y : V → Finset X := fun v =>
    N v ∪ Finset.univ.filter fun x => ∃ e, tl e = v ∧ x ∈ R e
  have memY : ∀ v x, x ∈ Y v ↔ x ∈ N v ∨ ∃ e, tl e = v ∧ x ∈ R e := fun v x => by
    simp [Y]
  have hnotinc : ∀ v e, tl e ≠ v → hd e ≠ v → ∀ d, edge d = e → vertex d ≠ v := by
    intro v e h1 h2 d hd'
    rcases hcases d with h | h
    · rw [h, hd']; exact h1
    · rw [h, hd']; exact h2
  have hYuniq : ∀ v w x, x ∈ Y v → x ∈ Y w → v = w := by
    intro v w x hv hw
    by_contra hvw
    rw [memY] at hv hw
    rcases hv with hv | ⟨e, he, hxe⟩ <;> rcases hw with hw | ⟨e', he', hxe'⟩
    · exact Finset.disjoint_left.1 (hVV v w hvw) hv hw
    · -- `x ∈ N v` and `x ∈ R e'` with tail `w`
      by_cases hh : hd e' = v
      · subst hh; exact Set.disjoint_left.1 (hRB e') hxe' hv
      · exact Finset.disjoint_left.1 (hVE v e' (hnotinc v e' (fun h => hvw (h.symm.trans he')) hh))
          hv (hRC e' hxe')
    · by_cases hh : hd e = w
      · subst hh; exact Set.disjoint_left.1 (hRB e) hxe hw
      · exact Finset.disjoint_left.1
          (hVE w e (hnotinc w e (fun h => hvw (he.symm.trans h)) hh)) hw (hRC e hxe)
    · have hee : e ≠ e' := fun h => hvw (he.symm.trans (h ▸ he'))
      exact Finset.disjoint_left.1 (hEE e e' hee) (hRC e hxe) (hRC e' hxe')
  let ρ : V → X := fun v => (hNn v).choose
  have hρN : ∀ v, ρ v ∈ N v := fun v => (hNn v).choose_spec
  have hρY : ∀ v, ρ v ∈ Y v := fun v => (memY v _).2 (Or.inl (hρN v))
  have hρ : Function.Injective ρ := fun v w h => hYuniq v w (ρ v) (hρY v) (h ▸ hρY w)
  have hYsub : ∀ v, (N v : Set X) ⊆ (Y v : Set X) := fun v x hx => (memY v x).2 (Or.inl hx)
  have hRsub : ∀ e, R e ⊆ (Y (tl e) : Set X) := fun e x hx => (memY _ x).2 (Or.inr ⟨e, rfl, hx⟩)
  have hconnY : ∀ v, ∀ y ∈ Y v, Reach K (Y v : Set X) (ρ v) y := by
    intro v y hy
    rcases (memY v y).1 hy with hy | ⟨e, rfl, hye⟩
    · exact (hNc v _ (hρN _) y hy).mono (hYsub v)
    · obtain ⟨a', ha', ha'y⟩ := hRr e y hye
      exact ((hNc _ _ (hρN _) a' ha'.1).mono (hYsub _)).trans (ha'y.mono (hRsub e))
  choose Lf hLf hLfch using fun v => exists_forestList (K := K) (Y v) (ρ v) (hconnY v)
  let F : List (SDart K) := (Finset.univ : Finset V).toList.flatMap Lf
  have memF : ∀ f, f ∈ F ↔ ∃ v, f ∈ Lf v := fun f => by simp [F, List.mem_flatMap]
  have hFY : ∀ f ∈ F, ∃ v, f.1.1 ∈ Y v ∧ f.1.2 ∈ Y v := fun f hf => by
    obtain ⟨v, hv⟩ := (memF f).1 hf
    exact ⟨v, (hLf v).mem f hv⟩
  have hchild : ∀ w, w ∈ F.map (fun d : SDart K => d.1.1) ↔ ∃ v, w ∈ Y v ∧ w ≠ ρ v := by
    intro w
    rw [List.map_flatMap, List.mem_flatMap]
    simp only [Finset.mem_toList, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv⟩; exact ⟨v, (hLfch v w).1 hv⟩
    · rintro ⟨v, hv⟩; exact ⟨v, (hLfch v w).2 hv⟩
  -- the darts of `G`
  obtain ⟨p, hp1, hp2⟩ : ∃ p : D → X × X, (∀ d, d = de (edge d) → p d = (a (edge d), b (edge d)))
      ∧ (∀ d, d ≠ de (edge d) → p d = (b (edge d), a (edge d))) :=
    ⟨fun d => if d = de (edge d) then (a (edge d), b (edge d)) else (b (edge d), a (edge d)),
      fun d h => ite_true_of h _ _, fun d h => ite_false_of h _ _⟩
  have hpA : ∀ d, Adj K (p d).1 (p d).2 := by
    intro d
    by_cases h : d = de (edge d)
    · rw [hp1 d h]; exact hab _
    · rw [hp2 d h]; exact (hab _).symm
  let ι : D → SDart K := fun d => ⟨p d, (hpA d).1, (hpA d).2⟩
  have hι1 : ∀ d, d = de (edge d) → (ι d).1 = (a (edge d), b (edge d)) := hp1
  have hι2 : ∀ d, d ≠ de (edge d) → (ι d).1 = (b (edge d), a (edge d)) := hp2
  have haY : ∀ e, a e ∈ Y (tl e) := fun e => hRsub e (haR e)
  have hbY : ∀ e, b e ∈ Y (hd e) := fun e => hYsub _ (hb e).1
  have hιY : ∀ d, (ι d).1.1 ∈ Y (vertex d) ∧ (ι d).1.2 ∈ Y (vertex (rev d)) := by
    intro d
    rcases hcases d with h | h
    · rw [hι1 d h]
      have e1 : vertex d = tl (edge d) := congrArg vertex h
      have e2 : vertex (rev d) = hd (edge d) := congrArg (fun x => vertex (rev x)) h
      rw [e1, e2]; exact ⟨haY _, hbY _⟩
    · have h' : d ≠ de (edge d) := fun h'' => hrevne _ (h.symm.trans h'')
      rw [hι2 d h']
      have e1 : vertex d = hd (edge d) := congrArg vertex h
      have e2 : vertex (rev d) = tl (edge d) :=
        (congrArg (fun x => vertex (rev x)) h).trans (by rw [hrr])
      rw [e1, e2]; exact ⟨hbY _, haY _⟩
  have hιNe : ∀ d, (ι d).1.1 ∈ Ne (edge d) ∧ (ι d).1.2 ∈ Ne (edge d) := by
    intro d
    by_cases h : d = de (edge d)
    · rw [hι1 d h]; exact ⟨hRC _ (haR _), (hb _).2⟩
    · rw [hι2 d h]; exact ⟨(hb _).2, hRC _ (haR _)⟩
  have hιrev : ∀ d, revFun (ι d) = ι (rev d) := by
    intro d
    apply Subtype.ext
    rcases hcases d with h | h
    · have h' : rev d ≠ de (edge (rev d)) := by
        rw [hedge_rev]; intro h''; exact hrevne _ (h''.trans h.symm)
      rw [hι2 _ h', hedge_rev]
      show ((ι d).1.2, (ι d).1.1) = _
      rw [hι1 d h]
    · have h' : rev d = de (edge (rev d)) := by
        rw [hedge_rev]; exact (congrArg rev h).trans (hrr _)
      have h'' : d ≠ de (edge d) := fun h3 => hrevne _ (h.symm.trans h3)
      rw [hι1 _ h', hedge_rev]
      show ((ι d).1.2, (ι d).1.1) = _
      rw [hι2 d h'']
  have hι : Function.Injective ι := by
    intro d d' h
    have hee : edge d = edge d' := by
      by_contra hne'
      exact Finset.disjoint_left.1 (hEE _ _ hne') (hιNe d).1 (h ▸ (hιNe d').1)
    rcases hcases d with h1 | h1 <;> rcases hcases d' with h2 | h2
    · rw [h1, h2, hee]
    · exfalso
      have hd2 : d' ≠ de (edge d') := fun h => hrevne _ (h2.symm.trans h)
      have := congrArg (fun x : SDart K => x.1.1) h
      rw [hι1 d h1, hι2 d' hd2, ← hee] at this
      exact (hab _).1 this
    · exfalso
      have hd1 : d ≠ de (edge d) := fun h => hrevne _ (h1.symm.trans h)
      have := congrArg (fun x : SDart K => x.1.1) h
      rw [hι2 d hd1, hι1 d' h2, ← hee] at this
      exact (hab _).1 this.symm
    · rw [h1, h2, hee]
  -- the forest and its roots
  let root : X → X := fun w => if h : ∃ v, w ∈ Y v then ρ h.choose else w
  have hroot_mem : ∀ v w, w ∈ Y v → root w = ρ v := by
    intro v w hw
    have h : ∃ v, w ∈ Y v := ⟨v, hw⟩
    show (if h : ∃ v, w ∈ Y v then ρ h.choose else w) = ρ v
    rw [dite_eq_left h, hYuniq _ _ w h.choose_spec hw]
  have hR2 : ∀ w, w ∉ F.map (fun d : SDart K => d.1.1) → root w = w := by
    intro w hw
    by_cases h : ∃ v, w ∈ Y v
    · obtain ⟨v, hv⟩ := h
      rw [hroot_mem v w hv]
      by_contra hne'
      exact hw ((hchild w).2 ⟨v, hv, fun h => hne' h.symm⟩)
    · show (if h : ∃ v, w ∈ Y v then ρ h.choose else w) = w
      rw [dite_eq_right h]
  have hR3 : ∀ f ∈ F, root f.1.1 = root f.1.2 := by
    intro f hf
    obtain ⟨v, h1, h2⟩ := hFY f hf
    rw [hroot_mem v _ h1, hroot_mem v _ h2]
  have hord : Ordered (revPerm K) (fun d : SDart K => d.1.1) F :=
    ordered_flatMap _ _ Lf (fun v => (hLf v).ord)
      (fun v w hvw x hx hmem => by
        have hxv := ((hLf v).mem x hx).2
        obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hmem
        have hyw := ((hLf w).mem y hy).1
        have : x.1.2 ∈ Y w := by
          have := hyx.trans (show (revPerm K x).1.1 = x.1.2 from rfl); rw [← this]; exact hyw
        exact hvw (hYuniq v w _ hxv this))
      _ (Finset.nodup_toList _)
  have hnd : (F.map fun d : SDart K => d.1.1).Nodup := by
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun v _ => (hLf v).nodup, ?_⟩
    refine (Finset.nodup_toList _).pairwise_of_forall_ne fun v _ w _ hvw => ?_
    intro x hxv hxw
    have h1 := ((hLfch v x).1 hxv).1
    have h2 := ((hLfch w x).1 hxw).1
    exact hvw (hYuniq v w x h1 h2)
  have hedge : ∀ f ∈ F, ∀ f' ∈ F, f' ≠ revFun f := by
    intro f hf f' hf' h
    exact ordered_not_rev (revPerm K) (fun x => revFun_revFun x) _ F hord f hf
      (show revFun f ∈ F by rw [← h]; exact hf')
  let Keep : Finset (SDart K) :=
    F.toFinset ∪ (F.map revFun).toFinset ∪ Finset.univ.image ι
  have hιF : ∀ d, ι d ∉ F := by
    intro d hd'
    obtain ⟨v, h1, h2⟩ := hFY _ hd'
    have e1 := hYuniq _ _ _ (hιY d).1 h1
    have e2 := hYuniq _ _ _ (hιY d).2 h2
    exact hloop d (e2.trans e1.symm)
  refine hasRotationOfGenusLEWith_of_surface_model hK hc ho g hχ Keep ?_ F ?_ hnd hord hedge root
    hR2 hR3 rev vertex edge hrr hloop hfib (fun e => ⟨de e, hde e⟩) hdeg ι hι ?_ hιrev ρ hρ ?_
    c κ hκs hκe
  · intro h hh
    simp only [Keep, Finset.mem_union, List.mem_toFinset, List.mem_map, Finset.mem_image,
      Finset.mem_univ, true_and] at hh ⊢
    rcases hh with (hh | ⟨f, hf, rfl⟩) | ⟨g', rfl⟩
    · exact Or.inl (Or.inr ⟨h, hh, rfl⟩)
    · exact Or.inl (Or.inl (by rw [revFun_revFun]; exact hf))
    · exact Or.inr ⟨rev g', (hιrev g').symm⟩
  · intro f hf
    simp [Keep, hf]
  · intro h
    simp only [Keep, Finset.mem_union, List.mem_toFinset, List.mem_map, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨(hh | ⟨f, hf, rfl⟩) | ⟨g', rfl⟩, h1, h2⟩
      · exact absurd hh h1
      · exact absurd (by rw [revFun_revFun]; exact hf) h2
      · exact ⟨g', rfl⟩
    · rintro ⟨g', rfl⟩
      exact ⟨Or.inr ⟨g', rfl⟩, hιF g', by rw [hιrev]; exact hιF _⟩
  · intro d
    exact hroot_mem _ _ (hιY d).1

end HananiTutteGenusThree.Embedding
