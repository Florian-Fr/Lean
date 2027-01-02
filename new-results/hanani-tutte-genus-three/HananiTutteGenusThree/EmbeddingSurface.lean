import HananiTutteGenusThree.EmbeddingStates
import HananiTutteGenusThree.RibbonRealization

/-!
# The rotation of the 1-skeleton of an oriented triangulated surface

Milestone M3 of the proof of `EmbeddingRotationPrinciple`. Let `K` be a triangulated closed
surface with a coherent orientation `o` of its triangles. Its darts are the ordered pairs `(a, b)`
of the ends of an edge (`SDart K`), the reversal exchanges them, and the rotation sends `(a, b)`
to `(a, c)` for the unique `c` such that the triangle `a, b, c` is oriented as `a, b, c`
(`surfaceState`).

* `surface_vertex_sameCycle`: the darts at a vertex form one cycle of the rotation (the link of
  the vertex is connected);
* `cycleCard_surface_σ`, `cycleCard_surface_α`, `cycleCard_surface_face`: the cycles of the
  rotation, of the reversal and of the face permutation are the vertices, the edges and the
  triangles of `K`; hence `chi_surfaceState`: the Euler characteristic of the state is `χ(K)`;
* `bound_surfaceState`: if `K` is connected, then every colouring has one colour, so
  `Bound (surfaceState) (2 - χ(K))`.
-/

namespace HananiTutteGenusThree.Embedding

open Equiv Equiv.Perm HananiTutteGenusThree.RotationMinor TopComb.TriangulatedSurfaces
open TopComb.Pseudomanifold PreAbstractSimplicialComplex

set_option linter.unusedSectionVars false

/-- Permutation cycles counted by an invariant labelling whose fibres are single cycles. -/
theorem cycleCard_eq_of_label {D L : Type} [Finite D] [DecidableEq D] (p : Perm D) (l : D → L)
    (hinv : ∀ d, l (p d) = l d) (hsurj : Function.Surjective l)
    (hfib : ∀ x y, l x = l y → p.SameCycle x y) : cycleCard p = Nat.card L := by
  let f : Cycles p → L := descend p l hinv
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨d, rfl⟩ := hsurj z
    exact ⟨label p d, rfl⟩
  have hi : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b hab
    exact (label_eq_iff p a b).2 (hfib a b hab)
  exact Nat.card_eq_of_bijective f ⟨hi, hs⟩

variable {W : Type} [Fintype W] [DecidableEq W] {K : PreAbstractSimplicialComplex W}
  {o : W → W → W → Prop}

/-! ### Oriented triangles -/

/-- The triangle `a, b, c` of `K`, with three different vertices, carries the cyclic order
`a, b, c`. -/
def OT (K : PreAbstractSimplicialComplex W) (o : W → W → W → Prop) (a b c : W) : Prop :=
  ({a, b, c} : Finset W) ∈ K ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ o a b c

theorem triple_rot (a b c : W) : ({b, c, a} : Finset W) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem triple_swap (a b c : W) : ({b, a, c} : Finset W) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem OT.rot (ho : IsCoherentOrientation K o) {a b c : W} (h : OT K o a b c) :
    OT K o b c a := by
  obtain ⟨hK, h1, h2, h3, hf⟩ := h
  exact ⟨by rw [triple_rot]; exact hK, h2, Ne.symm h3, Ne.symm h1,
    ((ho a b c hK h1 h2 h3).1).1 hf⟩

theorem OT.not_swap (ho : IsCoherentOrientation K o) {a b c : W} (h : OT K o a b c) :
    ¬OT K o b a c := by
  obtain ⟨hK, h1, h2, h3, hf⟩ := h
  exact fun h' => ((ho a b c hK h1 h2 h3).2.1).1 hf h'.2.2.2.2

theorem OT.unique (ho : IsCoherentOrientation K o) {a b c d : W} (h : OT K o a b c)
    (h' : OT K o a b d) : c = d := by
  by_contra hne
  obtain ⟨hK, h1, h2, h3, hf⟩ := h
  obtain ⟨hK', -, h2', h3', hf'⟩ := h'
  exact ((ho a b c hK h1 h2 h3).2.2 d hK' (Ne.symm h3') (Ne.symm h2') (Ne.symm hne)).1 hf hf'

/-- Of the two cyclic orders of a triangle, exactly one is chosen. -/
theorem OT.or_swap (ho : IsCoherentOrientation K o) {a b c : W}
    (hK : ({a, b, c} : Finset W) ∈ K) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) :
    OT K o a b c ∨ OT K o a c b := by
  by_cases hf : o a b c
  · exact Or.inl ⟨hK, h1, h2, h3, hf⟩
  · right
    have hK' : ({b, a, c} : Finset W) ∈ K := by rw [triple_swap]; exact hK
    have hba : o b a c := by
      by_contra hn
      exact hf (((ho a b c hK h1 h2 h3).2.1).2 hn)
    have := OT.rot ho ⟨hK', Ne.symm h1, h3, h2, hba⟩
    exact this

/-- A `3`-set containing `a ≠ b` is `{a, b, c}` with a third vertex `c`. -/
theorem exists_third {a b : W} {σ : Finset W} (hab : a ≠ b) (h : {a, b} ⊆ σ)
    (hσ : σ.card = 2 + 1) : ∃ c, σ = {a, b, c} ∧ b ≠ c ∧ a ≠ c := by
  have h1 : (σ \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset h, hσ, Finset.card_pair hab]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
  have h2 : c ∈ σ \ {a, b} := hc ▸ Finset.mem_singleton_self c
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at h2
  refine ⟨c, ?_, fun h => h2.2.2 h.symm, fun h => h2.2.1 h.symm⟩
  rw [← Finset.union_sdiff_of_subset h, hc]
  ext x
  simp

/-- Every oriented edge `a, b` of a coherently oriented triangulated surface continues to an
oriented triangle `a, b, c`. -/
theorem exists_OT (hK : IsTriangulatedSurface K) (ho : IsCoherentOrientation K o) {a b : W}
    (hab : a ≠ b) (he : ({a, b} : Finset W) ∈ K) : ∃ c, OT K o a b c := by
  obtain ⟨σ, τ, hne, hst⟩ := Set.ncard_eq_two.1 (hK.ncard_incidentFacets he (Finset.card_pair hab))
  have h1 : σ ∈ K.incidentFacets 2 {a, b} := hst ▸ by simp
  have h2 : τ ∈ K.incidentFacets 2 {a, b} := hst ▸ by simp
  rw [mem_incidentFacets_iff] at h1 h2
  obtain ⟨c, rfl, hbc, hac⟩ := exists_third hab h1.2.1 h1.2.2
  obtain ⟨d, rfl, hbd, had⟩ := exists_third hab h2.2.1 h2.2.2
  have hcd : d ≠ c := fun h => hne (by rw [h])
  by_cases hf : o a b c
  · exact ⟨c, h1.1, hab, hbc, hac, hf⟩
  · refine ⟨d, h2.1, hab, hbd, had, ?_⟩
    by_contra hd
    exact hf (((ho a b c h1.1 hab hbc hac).2.2 d h2.1 (Ne.symm had) (Ne.symm hbd) hcd).2 hd)

/-! ### Darts and the rotation -/

/-- The darts of `K`: ordered pairs of the two ends of an edge. -/
def SDart (K : PreAbstractSimplicialComplex W) : Type :=
  {p : W × W // p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset W) ∈ K}

instance : DecidableEq (SDart K) := by unfold SDart; infer_instance

noncomputable instance : Fintype (SDart K) := by unfold SDart; exact Fintype.ofFinite _

/-- The next vertex around `a` after `b`. -/
noncomputable def succV (K : PreAbstractSimplicialComplex W) (o : W → W → W → Prop)
    (a b : W) : W :=
  by classical exact if h : ∃ c, OT K o a b c then Classical.choose h else b

theorem succV_spec (hK : IsTriangulatedSurface K) (ho : IsCoherentOrientation K o) {a b : W}
    (hab : a ≠ b) (he : ({a, b} : Finset W) ∈ K) : OT K o a b (succV K o a b) := by
  have h := exists_OT hK ho hab he
  have he : succV K o a b = Classical.choose h := by unfold succV; simp [h]
  rw [he]
  exact Classical.choose_spec h

theorem succV_mem (a b : W) (hab : a ≠ b) (he : ({a, b} : Finset W) ∈ K) :
    a ≠ succV K o a b ∧ ({a, succV K o a b} : Finset W) ∈ K := by
  unfold succV
  split_ifs with h
  · obtain ⟨hK, -, -, h3, -⟩ := Classical.choose_spec h
    refine ⟨h3, (K.isRelLowerSet_faces hK).2 ?_ (by simp)⟩
    intro x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact ⟨hab, he⟩

/-- The rotation, as a function. -/
noncomputable def sigmaFun (K : PreAbstractSimplicialComplex W) (o : W → W → W → Prop)
    (d : SDart K) : SDart K :=
  ⟨(d.1.1, succV K o d.1.1 d.1.2), succV_mem d.1.1 d.1.2 d.2.1 d.2.2⟩

/-- The reversal of a dart. -/
def revFun (d : SDart K) : SDart K :=
  ⟨(d.1.2, d.1.1), d.2.1.symm, by rw [Finset.pair_comm]; exact d.2.2⟩

theorem revFun_revFun (d : SDart K) : revFun (revFun d) = d := rfl

theorem sigmaFun_spec (hK : IsTriangulatedSurface K) (ho : IsCoherentOrientation K o)
    (d : SDart K) : OT K o d.1.1 d.1.2 (sigmaFun K o d).1.2 :=
  succV_spec hK ho d.2.1 d.2.2

/-- The rotation is determined by its oriented triangle. -/
theorem sigmaFun_eq (hK : IsTriangulatedSurface K) (ho : IsCoherentOrientation K o)
    (d : SDart K) {c : W} (h : OT K o d.1.1 d.1.2 c) : (sigmaFun K o d).1 = (d.1.1, c) :=
  Prod.ext rfl (OT.unique ho (sigmaFun_spec hK ho d) h)

theorem sigmaFun_injective (hK : IsTriangulatedSurface K) (ho : IsCoherentOrientation K o) :
    Function.Injective (sigmaFun K o) := by
  intro d d' h
  have h1 : (sigmaFun K o d).1.1 = (sigmaFun K o d').1.1 :=
    congrArg (fun x : SDart K => x.1.1) h
  change d.1.1 = d'.1.1 at h1
  have h2 : (sigmaFun K o d).1.2 = (sigmaFun K o d').1.2 :=
    congrArg (fun x : SDart K => x.1.2) h
  have s := (sigmaFun_spec hK ho d).rot ho |>.rot ho
  have s' := (sigmaFun_spec hK ho d').rot ho |>.rot ho
  rw [← h2, ← h1] at s'
  exact Subtype.ext (Prod.ext h1 (OT.unique ho s s'))

/-- The rotation of an oriented triangulated surface. -/
noncomputable def sigmaPerm (hK : IsTriangulatedSurface K) (ho : IsCoherentOrientation K o) :
    Perm (SDart K) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (sigmaFun_injective hK ho))

/-- The reversal. -/
def revPerm (K : PreAbstractSimplicialComplex W) : Perm (SDart K) :=
  Function.Involutive.toPerm revFun revFun_revFun

/-- **The rotation state of an oriented triangulated surface.** -/
noncomputable def surfaceState (hK : IsTriangulatedSurface K) (ho : IsCoherentOrientation K o) :
    RotState (SDart K) :=
  ⟨sigmaPerm hK ho, revPerm K⟩

variable (hK : IsTriangulatedSurface K) (ho : IsCoherentOrientation K o)

@[simp] theorem surfaceState_σ (d : SDart K) : (surfaceState hK ho).σ d = sigmaFun K o d := rfl

@[simp] theorem surfaceState_α (d : SDart K) : (surfaceState hK ho).α d = revFun d := rfl

theorem revFun_ne (d : SDart K) : revFun d ≠ d := fun h =>
  d.2.1 (congrArg (fun x : SDart K => x.1.2) h)

theorem surfaceState_wf : (surfaceState hK ho).WF :=
  ⟨fun d => revFun_revFun d, fun d h => absurd h (revFun_ne d)⟩

theorem surfaceState_active (d : SDart K) : d ∈ (surfaceState hK ho).active := by
  rw [RotState.mem_active]
  exact revFun_ne d

theorem surfaceState_dead : (surfaceState hK ho).dead = ∅ := by
  ext d
  simp only [RotState.mem_dead, surfaceState_α, Finset.notMem_empty, iff_false]
  exact revFun_ne d

/-! ### Vertices -/

/-- The two darts of a triangle at a common vertex lie in one cycle of the rotation. -/
theorem sameCycle_of_triangle {a x y : W} (hK3 : ({a, x, y} : Finset W) ∈ K) (hax : a ≠ x)
    (hay : a ≠ y) (hxy : x ≠ y) (dx dy : SDart K) (hdx : dx.1 = (a, x)) (hdy : dy.1 = (a, y)) :
    (surfaceState hK ho).σ.SameCycle dx dy := by
  rcases OT.or_swap ho hK3 hax hxy hay with h | h
  · have hs : sigmaFun K o dx = dy := by
      apply Subtype.ext
      rw [sigmaFun_eq hK ho dx (by rw [hdx]; exact h), hdx, hdy]
    exact ⟨1, by rw [zpow_one]; exact hs⟩
  · have hs : sigmaFun K o dy = dx := by
      apply Subtype.ext
      rw [sigmaFun_eq hK ho dy (by rw [hdy]; exact h), hdx, hdy]
    exact Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact hs⟩

theorem mem_link_of_dart (d : SDart K) : ({d.1.2} : Finset W) ∈ link K {d.1.1} := by
  rw [mem_link]
  refine ⟨(K.isRelLowerSet_faces d.2.2).2 (Finset.singleton_subset_iff.2 (by simp))
    (by simp), ?_, ?_⟩
  · rw [Finset.disjoint_singleton]; exact d.2.1.symm
  · rw [Finset.singleton_union, Finset.pair_comm]; exact d.2.2

/-- **The darts at a vertex form one cycle of the rotation**, as the link is connected. -/
theorem surface_vertex_sameCycle (d d' : SDart K) (h : d.1.1 = d'.1.1) :
    (surfaceState hK ho).σ.SameCycle d d' := by
  have hconn := ((isTriangulatedSurface_iff.1 hK).2.2 d.1.1
    ((K.isRelLowerSet_faces d.2.2).2 (Finset.singleton_subset_iff.2 (by simp))
      (by simp))).2
  have hpath := hconn d.1.2 d'.1.2 (mem_link_of_dart d) (by rw [h]; exact mem_link_of_dart d')
  -- all darts at `a = d.1.1` whose head is reached from `d.1.2` are in the cycle of `d`
  have key : ∀ y, Relation.ReflTransGen (fun p q => ({p, q} : Finset W) ∈ link K {d.1.1})
      d.1.2 y → ∀ e : SDart K, e.1 = (d.1.1, y) → (surfaceState hK ho).σ.SameCycle d e := by
    intro y hy
    induction hy with
    | refl =>
      intro e he
      have : e = d := Subtype.ext (by rw [he])
      rw [this]
    | tail _ hpq ih =>
      rename_i p q _
      intro e he
      rw [mem_link] at hpq
      obtain ⟨-, hdis, hun⟩ := hpq
      have hap : d.1.1 ≠ p := fun h' =>
        (Finset.disjoint_left.1 hdis) (show p ∈ ({p, q} : Finset W) by simp) (by simp [h'])
      have haq : d.1.1 ≠ q := fun h' =>
        (Finset.disjoint_left.1 hdis) (show q ∈ ({p, q} : Finset W) by simp) (by simp [h'])
      have hK3 : ({d.1.1, p, q} : Finset W) ∈ K := by
        rw [Finset.union_comm, Finset.singleton_union] at hun; exact hun
      have hpe : ({d.1.1, p} : Finset W) ∈ K :=
        (K.isRelLowerSet_faces hK3).2 (by intro x; simp; tauto) (by simp)
      let ep : SDart K := ⟨(d.1.1, p), hap, hpe⟩
      by_cases hpq' : p = q
      · subst hpq'
        have : e = ep := Subtype.ext he
        rw [this]
        exact ih ep rfl
      exact (ih ep rfl).trans (sameCycle_of_triangle hK ho hK3 hap haq hpq' ep e rfl he)
  exact key _ hpath d' (Prod.ext h.symm rfl)

/-! ### Counting cycles -/

/-- The set of faces of `K` with `k + 1` vertices. -/
abbrev FaceSet (K : PreAbstractSimplicialComplex W) (k : ℕ) : Set (Finset W) :=
  {σ : Finset W | σ ∈ K ∧ σ.card = k + 1}

theorem natCard_faceSet (k : ℕ) : Nat.card (FaceSet K k) = K.faceCount k := by
  rw [Nat.card_coe_set_eq, faceCount_def]

theorem cycleCard_surface_σ :
    cycleCard (surfaceState hK ho).σ = K.faceCount 0 := by
  rw [← natCard_faceSet]
  refine cycleCard_eq_of_label _ (fun d => (⟨{d.1.1}, ?_, ?_⟩ : FaceSet K 0)) ?_ ?_ ?_
  · exact (K.isRelLowerSet_faces d.2.2).2 (Finset.singleton_subset_iff.2 (by simp))
      (by simp)
  · simp
  · intro d; rfl
  · rintro ⟨σ, hσK, hσ⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hσ
    -- a vertex of a triangulated surface has an edge
    obtain ⟨m, c, hc, hL⟩ := hK.2 a hσK
    have hmem : ({c 0} : Finset W) ∈ link K {a} := (hL _).2 ⟨by simp, 0, by simp⟩
    rw [mem_link] at hmem
    obtain ⟨-, hdis, hun⟩ := hmem
    have hne : a ≠ c 0 := fun h =>
      (Finset.disjoint_left.1 hdis) (show c 0 ∈ ({c 0} : Finset W) by simp) (by simp [h])
    refine ⟨⟨(a, c 0), hne, ?_⟩, rfl⟩
    rw [Finset.singleton_union, Finset.pair_comm] at hun
    exact hun
  · intro x y h
    have : x.1.1 = y.1.1 := by
      have := congrArg (fun s : FaceSet K 0 => s.1) h
      simpa using this
    exact surface_vertex_sameCycle hK ho x y this

theorem cycleCard_surface_α :
    cycleCard (surfaceState hK ho).α = K.faceCount 1 := by
  rw [← natCard_faceSet]
  refine cycleCard_eq_of_label _ (fun d => (⟨{d.1.1, d.1.2}, d.2.2,
    Finset.card_pair d.2.1⟩ : FaceSet K 1)) ?_ ?_ ?_
  · intro d
    apply Subtype.ext
    exact Finset.pair_comm _ _
  · rintro ⟨σ, hσK, hσ⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hσ
    exact ⟨⟨(a, b), hab, hσK⟩, rfl⟩
  · intro x y h
    have h' : ({x.1.1, x.1.2} : Finset W) = {y.1.1, y.1.2} :=
      congrArg (fun s : FaceSet K 1 => s.1) h
    have hx1 : x.1.1 ∈ ({y.1.1, y.1.2} : Finset W) := h' ▸ by simp
    have hx2 : x.1.2 ∈ ({y.1.1, y.1.2} : Finset W) := h' ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    have hxne := x.2.1
    rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hxne
    · have : x = y := Subtype.ext (Prod.ext h1 h2)
      rw [this]
    · have : revFun x = y := Subtype.ext (Prod.ext h2 h1)
      exact ⟨1, by rw [zpow_one]; exact this⟩
    · exact absurd (h1.trans h2.symm) hxne

/-- The face permutation, on a dart `(a, b)`: `(b, c)` with the oriented triangle `b, a, c`. -/
theorem face_spec (d : SDart K) :
    ((surfaceState hK ho).σ * (surfaceState hK ho).α) d =
      sigmaFun K o (revFun d) ∧ OT K o d.1.2 d.1.1 (sigmaFun K o (revFun d)).1.2 :=
  ⟨rfl, sigmaFun_spec hK ho (revFun d)⟩

/-- Going twice around a face: `(a, b) ↦ (b, c) ↦ (c, a)`. -/
theorem face_twice (d : SDart K) :
    let φ := (surfaceState hK ho).σ * (surfaceState hK ho).α
    (φ (φ d)).1 = ((φ d).1.2, d.1.1) := by
  intro φ
  have h1 := (face_spec hK ho d).2
  have hφ1 : (φ d).1 = (d.1.2, (sigmaFun K o (revFun d)).1.2) := rfl
  have h2 : (φ (φ d)).1 = ((φ d).1.2, (sigmaFun K o (revFun (φ d))).1.2) := rfl
  rw [h2]
  refine Prod.ext rfl ?_
  have hs := sigmaFun_spec hK ho (revFun (φ d))
  have hr : (revFun (φ d)).1 = ((sigmaFun K o (revFun d)).1.2, d.1.2) := by
    show ((φ d).1.2, (φ d).1.1) = _
    rw [hφ1]
  rw [hr] at hs
  exact OT.unique ho hs ((h1.rot ho).rot ho)

include hK ho in
theorem face_label_mem (d : SDart K) :
    ({d.1.1, d.1.2, (sigmaFun K o (revFun d)).1.2} : Finset W) ∈ FaceSet K 2 := by
  obtain ⟨hK3, h1, h2, h3, -⟩ := (face_spec hK ho d).2
  refine ⟨by rw [← triple_swap]; exact hK3, ?_⟩
  rw [Finset.card_insert_of_notMem, Finset.card_pair h3]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨Ne.symm h1, h2⟩

theorem cycleCard_surface_face :
    cycleCard ((surfaceState hK ho).σ * (surfaceState hK ho).α) = K.faceCount 2 := by
  set φ := (surfaceState hK ho).σ * (surfaceState hK ho).α with hφ
  rw [← natCard_faceSet]
  have hφd : ∀ d : SDart K, (φ d).1 = (d.1.2, (sigmaFun K o (revFun d)).1.2) := fun _ => rfl
  let l : SDart K → FaceSet K 2 := fun d => ⟨_, face_label_mem hK ho d⟩
  have hl : ∀ d, (l d).1 = {d.1.1, d.1.2, (φ d).1.2} := fun d => by rw [hφd]
  have hinv : ∀ d, l (φ d) = l d := by
    intro d
    apply Subtype.ext
    rw [hl, hl, face_twice hK ho d, hφd]
    simp only
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine cycleCard_eq_of_label φ l hinv ?_ ?_
  · rintro ⟨σ, hσK, hσ⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hσ
    -- the dart `(b, a)` of the oriented triangle, or `(c, a)`
    rcases OT.or_swap ho hσK hab hbc hac with h | h
    · have he : ({b, a} : Finset W) ∈ K :=
        (K.isRelLowerSet_faces hσK).2 (by intro x; simp; tauto) (by simp)
      let d : SDart K := ⟨(b, a), Ne.symm hab, he⟩
      refine ⟨d, Subtype.ext ?_⟩
      rw [hl, hφd]
      have hs := sigmaFun_spec hK ho (revFun d)
      have hc : (sigmaFun K o (revFun d)).1.2 = c := OT.unique ho hs h
      rw [hc]
      exact triple_swap a b c
    · have he : ({c, a} : Finset W) ∈ K :=
        (K.isRelLowerSet_faces hσK).2 (by intro x; simp; tauto) (by simp)
      let d : SDart K := ⟨(c, a), Ne.symm hac, he⟩
      refine ⟨d, Subtype.ext ?_⟩
      rw [hl, hφd]
      have hs := sigmaFun_spec hK ho (revFun d)
      have hc : (sigmaFun K o (revFun d)).1.2 = b := OT.unique ho hs h
      rw [hc]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  · intro x y hxy
    -- `x = (a, b)` with the oriented triangle `b, a, c`; the darts of this face are
    -- `(a, b), (b, c), (c, a)`
    have hx := (face_spec hK ho x).2
    have hy := (face_spec hK ho y).2
    have hset : ({x.1.1, x.1.2, (φ x).1.2} : Finset W) = {y.1.1, y.1.2, (φ y).1.2} := by
      rw [← hl, ← hl, hxy]
    rw [hφd, hφd] at hset
    set a := x.1.1
    set b := x.1.2
    set c := (sigmaFun K o (revFun x)).1.2
    set p := y.1.1
    set q := y.1.2
    set r := (sigmaFun K o (revFun y)).1.2
    obtain ⟨-, hba, hac', hbc, -⟩ := hx
    obtain ⟨-, hqp, hpr, hqr, -⟩ := hy
    have hp : p ∈ ({a, b, c} : Finset W) := hset ▸ by simp
    have hq : q ∈ ({a, b, c} : Finset W) := hset ▸ by simp
    have hr : r ∈ ({a, b, c} : Finset W) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
    have hφ2 := face_twice hK ho x
    have hc1 : (φ x).1 = (b, c) := hφd x
    have hc2 : (φ (φ x)).1 = (c, a) := by rw [hφ2, hc1]
    have sx : φ.SameCycle x x := SameCycle.refl _ _
    have s1 : φ.SameCycle x (φ x) := ⟨1, by rw [zpow_one]⟩
    have s2 : φ.SameCycle x (φ (φ x)) := ⟨2, by rw [zpow_two, Perm.mul_apply]⟩
    have hOT : OT K o b a c := (face_spec hK ho x).2
    -- the reversed darts `(b, a), (c, b), (a, c)` cannot have their face on this triangle
    have hyOT : OT K o q p r := (face_spec hK ho y).2
    have hcOT : OT K o c b a := (hOT.rot ho).rot ho
    have haOT : OT K o a c b := hOT.rot ho
    rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq
    · exact absurd (hp.trans hq.symm) (Ne.symm hqp)
    · exact (show y = x from Subtype.ext (Prod.ext hp hq)) ▸ sx
    · -- `y = (a, c)`: the face of `(a, c)` would be `c, a, b`, not oriented
      exfalso
      have hr' : r = b := by
        rcases hr with hr | hr | hr <;>
          first
          | exact hr
          | exact absurd (hr.trans hp.symm) (Ne.symm hpr)
          | exact absurd (hr.trans hq.symm) (Ne.symm hqr)
      rw [hp, hq, hr'] at hyOT
      exact hOT.not_swap ho (hyOT.rot ho)
    · -- `y = (b, a)`
      exfalso
      have hr' : r = c := by
        rcases hr with hr | hr | hr <;>
          first
          | exact hr
          | exact absurd (hr.trans hp.symm) (Ne.symm hpr)
          | exact absurd (hr.trans hq.symm) (Ne.symm hqr)
      rw [hp, hq, hr'] at hyOT
      exact hOT.not_swap ho hyOT
    · exact absurd (hp.trans hq.symm) (Ne.symm hqp)
    · have hy : φ x = y := Subtype.ext (Prod.ext (by rw [hc1]; exact hp.symm)
        (by rw [hc1]; exact hq.symm))
      rw [← hy]
      exact s1
    · have hy : φ (φ x) = y := Subtype.ext (Prod.ext (by rw [hc2]; exact hp.symm)
        (by rw [hc2]; exact hq.symm))
      rw [← hy]
      exact s2
    · -- `y = (c, b)`
      exfalso
      have hr' : r = a := by
        rcases hr with hr | hr | hr <;>
          first
          | exact hr
          | exact absurd (hr.trans hp.symm) (Ne.symm hpr)
          | exact absurd (hr.trans hq.symm) (Ne.symm hqr)
      rw [hp, hq, hr'] at hyOT
      exact (hOT.rot ho).not_swap ho (hyOT.rot ho)
    · exact absurd (hp.trans hq.symm) (Ne.symm hqp)

/-- **The Euler characteristic of the rotation state is that of the surface.** -/
theorem chi_surfaceState : (surfaceState hK ho).chi = K.eulerChar := by
  unfold RotState.chi
  rw [cycleCard_surface_σ, cycleCard_surface_face, cycleCard_surface_α, surfaceState_dead,
    hK.eulerChar_eq, Finset.card_empty]
  push_cast
  ring

/-- On a connected surface every colouring of the rotation state is constant. -/
theorem surface_colouring_const (hc : IsConnectedComplex K) {C : Type} (κ : SDart K → C)
    (hκ : (surfaceState hK ho).IsColouring κ) (x y : SDart K) : κ x = κ y := by
  have hcyc : ∀ d d' : SDart K, d.1.1 = d'.1.1 → κ d = κ d' := fun d d' h =>
    invariant_cycle _ κ (fun z => (hκ z).1) (surface_vertex_sameCycle hK ho d d' h)
  have key : ∀ u v : W, Relation.ReflTransGen (fun a b => ({a, b} : Finset W) ∈ K) u v →
      ∀ d d' : SDart K, d.1.1 = u → d'.1.1 = v → κ d = κ d' := by
    intro u v huv
    induction huv with
    | refl => intro d d' h h'; exact hcyc d d' (h.trans h'.symm)
    | tail _ hst ih =>
      rename_i s t _
      intro d d' hd hd'
      by_cases hst' : s = t
      · subst hst'; exact ih d d' hd hd'
      let e : SDart K := ⟨(s, t), hst', hst⟩
      have h1 := ih d e hd rfl
      have h2 : κ e = κ (revFun e) := ((hκ e).2).symm
      exact h1.trans (h2.trans (hcyc _ d' hd'.symm))
  have hx : ({x.1.1} : Finset W) ∈ K :=
    (K.isRelLowerSet_faces x.2.2).2 (Finset.singleton_subset_iff.2 (by simp)) (by simp)
  have hy : ({y.1.1} : Finset W) ∈ K :=
    (K.isRelLowerSet_faces y.2.2).2 (Finset.singleton_subset_iff.2 (by simp)) (by simp)
  exact key _ _ (hc.2 _ _ hx hy) x y rfl rfl

/-- **The bound for a connected oriented surface**: `Bound (surfaceState) (2 - χ(K))`. -/
theorem bound_surfaceState (hc : IsConnectedComplex K) :
    (surfaceState hK ho).Bound (2 - K.eulerChar) := by
  rw [← chi_surfaceState hK ho]
  exact RotState.bound_of_connected fun C κ hκ x _ y _ => surface_colouring_const hK ho hc κ hκ x y

end HananiTutteGenusThree.Embedding
