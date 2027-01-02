import HananiTutteGenusThree.EmbeddingMinor

/-!
# Minor models: from a contraction forest to a valid reduction

Milestone M4b of the proof of `EmbeddingRotationPrinciple`. A *minor model* of a multigraph `G`
in a host rotation state (with vertex labels `t` of the darts and reversal `α₀`) consists of

* a set `Keep` of darts closed under the reversal: the edges used by the model;
* a *contraction forest*: a list `F` of darts, each from a *child* vertex `t f` to its *parent*
  `t (α₀ f)`, with different children, listed so that the parent of every entry is not the child
  of this or a later entry (`Ordered`): parents come first;
* a map `root` from vertices to the roots of the forest (`root` is the identity on roots, and a
  child has the root of its parent);
* the remaining darts of `Keep` (not in a forest edge) are the darts of `G`, through an
  injection `ι`, and the root of the tail of `ι g` is `ρ (vertex g)` with `ρ` injective.

For example, the branch sets of a minor with spanning trees give the forest (a spanning tree of
each branch set, and the first edges of the paths that realize the edges of `G` but the last one),
and `ρ v` is the root of the tree of the branch set of `v`.

The reduction deletes the edges outside `Keep` (`deletionList`) and then contracts the forest
edges in the given order, each one merging a child into the root of its parent. It is valid
(`valid_forest`), its final labels are `root ∘ t`, and the darts left over are those of `G`.
Hence `minor_model_rotation` and, for the 1-skeleton of a surface,
`hasRotationOfGenusLEWith_of_surface_model`.
-/

namespace HananiTutteGenusThree.Embedding

open Equiv Equiv.Perm HananiTutteGenusThree.RotationMinor

set_option linter.unusedSectionVars false

variable {H : Type} [Fintype H] [DecidableEq H] {W : Type} [DecidableEq W]

/-! ### Labels and present darts along a list of steps -/

/-- The labels after a list of steps. -/
def labelsAfter (α₀ : Perm H) : (H → W) → List (Bool × H) → H → W
  | γ, [] => γ
  | γ, s :: L => labelsAfter α₀ (if s.1 then mergeCol γ s.2 (α₀ s.2) else γ) L

/-- The darts of the edges of a list of steps. -/
def edgeSet (α₀ : Perm H) : List (Bool × H) → Finset H
  | [] => ∅
  | s :: L => insert s.2 (insert (α₀ s.2) (edgeSet α₀ L))

theorem mem_edgeSet {α₀ : Perm H} {L : List (Bool × H)} {h : H} :
    h ∈ edgeSet α₀ L ↔ ∃ s ∈ L, h = s.2 ∨ h = α₀ s.2 := by
  induction L with
  | nil => simp [edgeSet]
  | cons s L ih =>
    simp only [edgeSet, Finset.mem_insert, ih, List.mem_cons]
    constructor
    · rintro (h1 | h1 | ⟨s', hs', h1⟩)
      · exact ⟨s, Or.inl rfl, Or.inl h1⟩
      · exact ⟨s, Or.inl rfl, Or.inr h1⟩
      · exact ⟨s', Or.inr hs', h1⟩
    · rintro ⟨s', hs' | hs', h1⟩
      · subst hs'; tauto
      · exact Or.inr (Or.inr ⟨s', hs', h1⟩)

theorem edgeSet_append (α₀ : Perm H) (L₁ L₂ : List (Bool × H)) :
    edgeSet α₀ (L₁ ++ L₂) = edgeSet α₀ L₁ ∪ edgeSet α₀ L₂ := by
  ext h
  simp only [mem_edgeSet, Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨s, hs | hs, h1⟩
    · exact Or.inl ⟨s, hs, h1⟩
    · exact Or.inr ⟨s, hs, h1⟩
  · rintro (⟨s, hs, h1⟩ | ⟨s, hs, h1⟩)
    · exact ⟨s, Or.inl hs, h1⟩
    · exact ⟨s, Or.inr hs, h1⟩

theorem labelsAfter_append (α₀ : Perm H) (L₁ L₂ : List (Bool × H)) :
    ∀ γ : H → W, labelsAfter α₀ γ (L₁ ++ L₂) = labelsAfter α₀ (labelsAfter α₀ γ L₁) L₂ := by
  induction L₁ with
  | nil => intro γ; rfl
  | cons s L ih => intro γ; exact ih _

theorem run_labels (α₀ : Perm H) (L : List (Bool × H)) :
    ∀ (S : RotState H) (γ : H → W) (A : Finset H),
      (run α₀ S γ A L).2.1 = labelsAfter α₀ γ L := by
  induction L with
  | nil => intro S γ A; rfl
  | cons s L ih => intro S γ A; exact ih _ _ _

theorem sdiff_pair_sdiff (A E : Finset H) (a b : H) :
    (A \ {a, b}) \ E = A \ insert a (insert b E) := by
  ext h
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem run_alive (α₀ : Perm H) (L : List (Bool × H)) :
    ∀ (S : RotState H) (γ : H → W) (A : Finset H),
      (run α₀ S γ A L).2.2 = A \ edgeSet α₀ L := by
  induction L with
  | nil => intro S γ A; simp [run, edgeSet]
  | cons s L ih =>
    intro S γ A
    change (run α₀ _ _ (A \ {s.2, α₀ s.2}) L).2.2 = _
    rw [ih, sdiff_pair_sdiff]
    rfl

theorem valid_append (α₀ : Perm H) (L₁ L₂ : List (Bool × H)) :
    ∀ (γ : H → W) (A : Finset H), Valid α₀ γ A (L₁ ++ L₂) ↔
      Valid α₀ γ A L₁ ∧ Valid α₀ (labelsAfter α₀ γ L₁) (A \ edgeSet α₀ L₁) L₂ := by
  induction L₁ with
  | nil => intro γ A; simp [Valid, labelsAfter, edgeSet]
  | cons s L ih =>
    intro γ A
    simp only [List.cons_append, Valid, labelsAfter]
    rw [ih, sdiff_pair_sdiff]
    tauto

/-! ### Deletions -/

theorem valid_deletions (α₀ : Perm H) (γ : H → W) (ds : List H) :
    ∀ (A : Finset H), ds.Pairwise (fun x y => y ≠ x ∧ y ≠ α₀ x) → (∀ d ∈ ds, d ∈ A) →
      (∀ d ∈ ds, γ d ≠ γ (α₀ d)) → Valid α₀ γ A (ds.map fun d => (false, d)) := by
  induction ds with
  | nil => intro A _ _ _; trivial
  | cons d ds ih =>
    intro A hp hm hl
    rw [List.pairwise_cons] at hp
    refine ⟨hm d (by simp), hl d (by simp), ?_⟩
    show Valid α₀ γ (A \ {d, α₀ d}) _
    refine ih _ hp.2 (fun d' hd' => ?_) (fun d' hd' => hl d' (by simp [hd']))
    have h1 := hp.1 d' hd'
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hm d' (by simp [hd']), h1.1, h1.2⟩

theorem labelsAfter_deletions (α₀ : Perm H) (ds : List H) :
    ∀ γ : H → W, labelsAfter α₀ γ (ds.map fun d => (false, d)) = γ := by
  induction ds with
  | nil => intro γ; rfl
  | cons d ds ih => intro γ; exact ih γ

/-- One dart of every edge outside `Keep`, chosen by an enumeration of the darts. -/
noncomputable def deletionList (α₀ : Perm H) (Keep : Finset H) : List H :=
  (Finset.univ.filter fun d => d ∉ Keep ∧
    Fintype.equivFin H d < Fintype.equivFin H (α₀ d)).toList

theorem deletionList_pairwise (α₀ : Perm H) (hα : ∀ d, α₀ (α₀ d) = d) (Keep : Finset H) :
    (deletionList α₀ Keep).Pairwise (fun x y => y ≠ x ∧ y ≠ α₀ x) := by
  refine (Finset.nodup_toList _).pairwise_of_forall_ne fun x hx y hy hxy => ⟨Ne.symm hxy, ?_⟩
  rintro rfl
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  rw [hα] at hy
  exact absurd (hx.2.trans hy.2) (lt_irrefl _)

theorem edgeSet_deletionList (α₀ : Perm H) (hα : ∀ d, α₀ (α₀ d) = d) (hfree : ∀ d, α₀ d ≠ d)
    (Keep : Finset H) (hKeep : ∀ d, d ∈ Keep → α₀ d ∈ Keep) (h : H) :
    h ∈ edgeSet α₀ ((deletionList α₀ Keep).map fun d => (false, d)) ↔ h ∉ Keep := by
  rw [mem_edgeSet]
  simp only [List.mem_map, deletionList, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, h1 | h1⟩
    · rw [h1]; exact hd.1
    · rw [h1]; exact fun h' => hd.1 (by rw [← hα d]; exact hKeep _ h')
  · intro hk
    rcases lt_or_gt_of_ne (fun he => hfree h ((Fintype.equivFin H).injective he).symm) with
      hlt | hlt
    · exact ⟨_, ⟨h, ⟨hk, hlt⟩, rfl⟩, Or.inl rfl⟩
    · refine ⟨_, ⟨α₀ h, ⟨fun h' => hk (by rw [← hα h]; exact hKeep _ h'), by rwa [hα]⟩, rfl⟩,
        Or.inr (hα h).symm⟩

/-! ### Contracting a forest -/

/-- The parents come first: the parent of every entry is not the child of this or a later
entry. -/
def Ordered (α₀ : Perm H) (t : H → W) : List H → Prop
  | [] => True
  | f :: F => t (α₀ f) ∉ (f :: F).map t ∧ Ordered α₀ t F

/-- **Contracting an ordered forest** is valid, and the final labels are the roots. Here `lam`
is the current relabelling of vertices: it fixes the children still to be contracted and sends
all other vertices to roots. -/
theorem valid_forest (α₀ : Perm H) (hα : ∀ d, α₀ (α₀ d) = d) (t : H → W) (C : Finset W)
    (root : W → W) (hR2 : ∀ w, w ∉ C → root w = w) (F : List H) :
    ∀ (lam : W → W) (A : Finset H), (∀ f ∈ F, t f ∈ C) → (F.map t).Nodup →
      Ordered α₀ t F → (∀ f ∈ F, root (t f) = root (t (α₀ f))) →
      (∀ f ∈ F, ∀ f' ∈ F, f' ≠ α₀ f) → (∀ f ∈ F, α₀ f ∈ A) →
      (∀ w ∈ F.map t, lam w = w) → (∀ w, w ∉ F.map t → lam w ∉ C) →
      (∀ w, root (lam w) = root w) →
      Valid α₀ (fun d => lam (t d)) A (F.map fun f => (true, α₀ f)) ∧
        ∀ d, labelsAfter α₀ (fun d => lam (t d)) (F.map fun f => (true, α₀ f)) d = root (t d) := by
  induction F with
  | nil =>
    intro lam A _ _ _ _ _ _ _ K2 K3
    refine ⟨trivial, fun d => ?_⟩
    have h1 := hR2 _ (K2 (t d) (by simp))
    show lam (t d) = root (t d)
    rw [← K3 (t d), h1]
  | cons f F ih =>
    intro lam A hC hnd hord hR3 hedge halive K1 K2 K3
    set c := t f
    set p := t (α₀ f)
    have hcC : c ∈ C := hC f (by simp)
    have hlc : lam c = c := K1 c (by simp [c])
    have hpn : p ∉ (f :: F).map t := hord.1
    have hlp : lam p ∉ C := K2 p hpn
    have hcF : c ∉ F.map t := (List.nodup_cons.1 (by simpa using hnd)).1
    have hnd' : (F.map t).Nodup := (List.nodup_cons.1 (by simpa using hnd)).2
    let lam' : W → W := fun w => if lam w = lam c then lam p else lam w
    have hmerge : (if (true, α₀ f).1 then mergeCol (fun d => lam (t d)) (true, α₀ f).2
        (α₀ (true, α₀ f).2) else fun d => lam (t d)) = fun d => lam' (t d) := by
      funext d
      show mergeCol (fun d => lam (t d)) (α₀ f) (α₀ (α₀ f)) d = _
      unfold mergeCol
      rw [hα]
    have hne : lam p ≠ lam c := by
      rw [hlc]; exact fun h => hlp (h ▸ hcC)
    have hal' : ∀ f' ∈ F, α₀ f' ∈ A \ {α₀ f, α₀ (α₀ f)} := by
      intro f' hf'
      have hff : f' ≠ f := fun h => by
        have hm : t f' ∈ F.map t := List.mem_map_of_mem hf'
        rw [h] at hm
        exact hcF hm
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, hα]
      exact ⟨halive f' (by simp [hf']), fun h => hff (α₀.injective h),
        fun h => hedge f' (by simp [hf']) f (by simp) h.symm⟩
    have K1' : ∀ w ∈ F.map t, lam' w = w := by
      intro w hw
      have hwc : w ≠ c := fun h => hcF (h ▸ hw)
      have : lam w ≠ lam c := by rw [K1 w (by simp [hw]), hlc]; exact hwc
      simp only [lam']
      rw [ite_false_of this]
      exact K1 w (by simp [hw])
    have K2' : ∀ w, w ∉ F.map t → lam' w ∉ C := by
      intro w hw
      simp only [lam']
      by_cases h : lam w = lam c
      · rw [ite_true_of h]; exact hlp
      · rw [ite_false_of h]
        have hwc : w ≠ c := fun h' => h (by rw [h'])
        refine K2 w ?_
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨hwc, hw⟩
    have K3' : ∀ w, root (lam' w) = root w := by
      intro w
      simp only [lam']
      by_cases h : lam w = lam c
      · rw [ite_true_of h, K3, ← hR3 f (by simp), ← K3 c, ← h, K3]
      · rw [ite_false_of h]; exact K3 w
    have hrest := ih lam' (A \ {α₀ f, α₀ (α₀ f)}) (fun f' hf' => hC f' (by simp [hf']))
      hnd' hord.2 (fun f' hf' => hR3 f' (by simp [hf']))
      (fun f₁ h₁ f₂ h₂ => hedge f₁ (by simp [h₁]) f₂ (by simp [h₂])) hal' K1' K2' K3'
    refine ⟨⟨halive f (by simp), ?_, ?_⟩, fun d => ?_⟩
    · show lam (t (α₀ f)) ≠ lam (t (α₀ (α₀ f)))
      rw [hα]; exact hne
    · rw [hmerge]; exact hrest.1
    · show labelsAfter α₀ (mergeCol (fun d => lam (t d)) (α₀ f) (α₀ (α₀ f)))
        (F.map fun f => (true, α₀ f)) d = _
      have hm2 : mergeCol (fun d => lam (t d)) (α₀ f) (α₀ (α₀ f)) = fun d => lam' (t d) := by
        funext d
        unfold mergeCol
        rw [hα]
      rw [hm2]; exact hrest.2 d

/-! ### The rotation of a minor model -/

section Model

variable {D V E : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E]

/-- **Minor models.** A minor model of `G` in a host rotation state with `Bound S₀ B` gives a
rotation of `G` with `2c - B ≤ |V| - |E| + #faces`. -/
theorem minor_model_rotation (S₀ : RotState H) (hS₀ : S₀.WF) (hact₀ : ∀ d, S₀.α d ≠ d)
    {B : ℤ} (hB : S₀.Bound B) (t : H → W) (ht1 : ∀ d, t (S₀.σ d) = t d)
    (ht2 : ∀ x y, t x = t y → S₀.σ.SameCycle x y) (ht3 : ∀ d, t d ≠ t (S₀.α d))
    (Keep : Finset H) (hKeep : ∀ d, d ∈ Keep → S₀.α d ∈ Keep) (F : List H)
    (hFK : ∀ f ∈ F, f ∈ Keep) (hnd : (F.map t).Nodup) (hord : Ordered S₀.α t F)
    (hedge : ∀ f ∈ F, ∀ f' ∈ F, f' ≠ S₀.α f) (root : W → W)
    (hR2 : ∀ w, w ∉ F.map t → root w = w)
    (hR3 : ∀ f ∈ F, root (t f) = root (t (S₀.α f)))
    (rev : D → D) (vertex : D → V) (edge : D → E) (hrr : ∀ d, rev (rev d) = d)
    (hfib : ∀ d a, edge a = edge d ↔ a = d ∨ a = rev d)
    (hsurj : Function.Surjective edge) (hdeg : ∀ v, 2 ≤ Fintype.card {d // vertex d = v})
    (ι : D → H) (hι : Function.Injective ι)
    (hdes : ∀ h, (h ∈ Keep ∧ h ∉ F ∧ S₀.α h ∉ F) ↔ ∃ g, ι g = h)
    (hιrev : ∀ g, S₀.α (ι g) = ι (rev g)) (ρ : V → W) (hρ : Function.Injective ρ)
    (hroot : ∀ g, root (t (ι g)) = ρ (vertex g))
    (c : ℕ) (κ : V → Fin c) (hκs : Function.Surjective κ)
    (hκe : ∀ d, κ (vertex (rev d)) = κ (vertex d)) :
    ∃ next : Perm D, IsRotation next vertex ∧
      2 * (c : ℤ) - B ≤ (Fintype.card V : ℤ) - Fintype.card E +
        faceCount (Function.Involutive.toPerm rev hrr) next := by
  classical
  set α₀ := S₀.α
  have hα : ∀ d, α₀ (α₀ d) = d := hS₀.α_α
  let dsL := (deletionList α₀ Keep).map fun d => (false, d)
  let fL := F.map fun f => (true, α₀ f)
  let C := (F.map t).toFinset
  have hdel := edgeSet_deletionList α₀ hα hact₀ Keep hKeep
  have hA1 : Finset.univ \ edgeSet α₀ dsL = Keep := by
    ext h; simp [dsL, hdel]
  have hV1 : Valid α₀ t Finset.univ dsL :=
    valid_deletions α₀ t _ _ (deletionList_pairwise α₀ hα Keep) (fun _ _ => Finset.mem_univ _)
      (fun d _ => ht3 d)
  have hforest := valid_forest α₀ hα t C root
    (fun w hw => hR2 w (by simpa [C] using hw)) F id Keep (fun f hf => by
      simpa [C] using List.mem_map_of_mem (f := t) hf) hnd hord hR3 hedge
    (fun f hf => hKeep f (hFK f hf)) (fun _ _ => rfl) (fun w hw => by simpa [C] using hw)
    (fun _ => rfl)
  have hlab1 : labelsAfter α₀ t dsL = t := labelsAfter_deletions α₀ _ t
  have hV : Valid α₀ t Finset.univ (dsL ++ fL) := by
    rw [valid_append, hlab1, hA1]
    exact ⟨hV1, hforest.1⟩
  have hrange : ∀ h, h ∈ (run α₀ S₀ t Finset.univ (dsL ++ fL)).2.2 ↔ ∃ g, ι g = h := by
    intro h
    have hdelh : h ∈ edgeSet α₀ dsL ↔ h ∉ Keep := hdel h
    rw [run_alive, edgeSet_append, ← hdes]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    rw [hdelh, not_not, mem_edgeSet]
    simp only [fL, List.mem_map]
    constructor
    · rintro ⟨hk, hn⟩
      refine ⟨hk, fun hf => hn ⟨_, ⟨h, hf, rfl⟩, Or.inr (hα h).symm⟩,
        fun hf => hn ⟨_, ⟨α₀ h, hf, rfl⟩, Or.inl (hα h).symm⟩⟩
    · rintro ⟨hk, hf1, hf2⟩
      refine ⟨hk, ?_⟩
      rintro ⟨_, ⟨f, hf, rfl⟩, h1 | h1⟩
      · exact hf2 (by simp only at h1; rw [h1, hα]; exact hf)
      · exact hf1 (by simp only at h1; rw [h1, hα]; exact hf)
  have hγ : ∀ g, (run α₀ S₀ t Finset.univ (dsL ++ fL)).2.1 (ι g) = ρ (vertex g) := by
    intro g
    rw [run_labels, labelsAfter_append, hlab1]
    exact (hforest.2 (ι g)).trans (hroot g)
  exact minor_rotation S₀ hS₀ hact₀ hB t ht1 ht2 (dsL ++ fL) hV rev vertex edge hrr hfib hsurj
    hdeg ι hι hrange hιrev ρ hρ hγ c κ hκs hκe

/-- **A minor model in the 1-skeleton of a surface.** If a finite loopless multigraph `G` of
minimum degree at least two has a minor model in the 1-skeleton of a connected coherently
oriented triangulated surface `K` with `χ(K) = 2 - 2g`, then `G` has a rotation system of genus
at most `g` with `c` components, for every surjective colouring of its vertices by `c` colours
that is constant along edges. -/
theorem hasRotationOfGenusLEWith_of_surface_model {X : Type} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X}
    (hK : TopComb.TriangulatedSurfaces.IsTriangulatedSurface K)
    (hc : TopComb.Pseudomanifold.IsConnectedComplex K) {o : X → X → X → Prop}
    (ho : TopComb.TriangulatedSurfaces.IsCoherentOrientation K o) (g : ℕ)
    (hχ : K.eulerChar = 2 - 2 * (g : ℤ))
    (Keep : Finset (SDart K)) (hKeep : ∀ d, d ∈ Keep → revFun d ∈ Keep) (F : List (SDart K))
    (hFK : ∀ f ∈ F, f ∈ Keep) (hnd : (F.map fun d : SDart K => d.1.1).Nodup)
    (hord : Ordered (surfaceState hK ho).α (fun d : SDart K => d.1.1) F)
    (hedge : ∀ f ∈ F, ∀ f' ∈ F, f' ≠ revFun f) (root : X → X)
    (hR2 : ∀ w, w ∉ (F.map fun d : SDart K => d.1.1) → root w = w)
    (hR3 : ∀ f ∈ F, root f.1.1 = root f.1.2)
    (rev : D → D) (vertex : D → V) (edge : D → E) (hrr : ∀ d, rev (rev d) = d)
    (hloop : ∀ d, vertex (rev d) ≠ vertex d) (hfib : ∀ d a, edge a = edge d ↔ a = d ∨ a = rev d)
    (hsurj : Function.Surjective edge) (hdeg : ∀ v, 2 ≤ Fintype.card {d // vertex d = v})
    (ι : D → SDart K) (hι : Function.Injective ι)
    (hdes : ∀ h, (h ∈ Keep ∧ h ∉ F ∧ revFun h ∉ F) ↔ ∃ g, ι g = h)
    (hιrev : ∀ g, revFun (ι g) = ι (rev g)) (ρ : V → X) (hρ : Function.Injective ρ)
    (hroot : ∀ g, root (ι g).1.1 = ρ (vertex g))
    (c : ℕ) (κ : V → Fin c) (hκs : Function.Surjective κ)
    (hκe : ∀ d, κ (vertex (rev d)) = κ (vertex d)) :
    HananiTutteGenusThree.Corollary.HasRotationOfGenusLEWith c D V E rev vertex edge g := by
  obtain ⟨next, hrot, hineq⟩ := minor_model_rotation (surfaceState hK ho) (surfaceState_wf hK ho)
    (fun d => (RotState.mem_active _).1 (surfaceState_active hK ho d))
    (bound_surfaceState hK ho hc) (fun d => d.1.1) (fun _ => rfl)
    (fun x y h => surface_vertex_sameCycle hK ho x y h) (fun d => d.2.1) Keep hKeep F hFK hnd
    hord hedge root hR2 hR3 rev vertex edge hrr hfib hsurj hdeg ι hι hdes hιrev ρ hρ hroot
    c κ hκs hκe
  refine hasRotationOfGenusLEWith_of_rotation hrr hloop hfib hsurj hdeg next hrot c g ?_
  rw [hχ] at hineq
  linarith

end Model

end HananiTutteGenusThree.Embedding
