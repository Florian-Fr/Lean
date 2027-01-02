import HananiTutteGenusThree.EmbeddingDipole
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

/-!
# The barycentric subdivision of a triangulated surface

Milestone M5 (second part) of the proof of `EmbeddingRotationPrinciple`. The barycentric
subdivision `Sd K` of a triangulated closed surface `K` (its vertices are the faces of `K`, its
faces the chains of faces) is again a triangulated closed surface, connected if `K` is
(`isTriangulatedSurface_sd`, `isConnectedComplex_sd`). The link of a vertex `x` of `Sd K` is a
cycle that alternates between faces `a i` and `b i` comparable with `x`
(`isCycleComplex_link_sd`):

* for a vertex `v` of `K`: the edges `{v, c j}` and the triangles `{v, c j, c (j + 1)}` at `v`,
  where `c` runs around the link of `v`;
* for an edge `{u, w}`: the two vertices and the two triangles at the edge;
* for a triangle `{p, q, r}`: its three vertices and three edges.

By the homeomorphism of the realizations and the classification of surfaces
(`IsTriangulatedSurface.nonempty_homeomorph_iff`), the subdivision has the same Euler
characteristic and is orientable if `K` is (`sd_invariants`).
-/

namespace HananiTutteGenusThree.Embedding

open TopComb.TriangulatedSurfaces TopComb.Pseudomanifold PreAbstractSimplicialComplex
open TauCeti.SetLike

set_option linter.unusedSectionVars false

variable {ι : Type} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

/-- The barycentric subdivision, as a precomplex on the faces of `K`. -/
noncomputable abbrev Sd (K : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex (Face K) :=
  (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K).toPreAbstractSimplicialComplex

/-- Two faces are comparable. -/
def Cmp (σ τ : Face K) : Prop := (σ : Finset ι) ⊆ τ ∨ (τ : Finset ι) ⊆ σ

theorem Cmp.symm {σ τ : Face K} (h : Cmp σ τ) : Cmp τ σ := Or.symm h

theorem Cmp.refl (σ : Face K) : Cmp σ σ := Or.inl subset_rfl

theorem mem_sd {s : Finset (Face K)} : s ∈ Sd K ↔ s.Nonempty ∧ ∀ y ∈ s, ∀ z ∈ s, Cmp y z :=
  TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'

theorem mem_link_sd {x : Face K} {s : Finset (Face K)} :
    s ∈ link (Sd K) {x} ↔
      s.Nonempty ∧ x ∉ s ∧ (∀ y ∈ s, Cmp x y) ∧ ∀ y ∈ s, ∀ z ∈ s, Cmp y z := by
  rw [mem_link_nonempty, Finset.disjoint_singleton_right, mem_sd]
  constructor
  · rintro ⟨hne, hx, -, h⟩
    refine ⟨hne, hx, fun y hy => h x (by simp) y (by simp [hy]),
      fun y hy z hz => h y (by simp [hy]) z (by simp [hz])⟩
  · rintro ⟨hne, hx, h1, h2⟩
    refine ⟨hne, hx, ⟨x, by simp⟩, fun y hy z hz => ?_⟩
    simp only [Finset.mem_union, Finset.mem_singleton] at hy hz
    rcases hy with hy | rfl <;> rcases hz with hz | rfl
    · exact h2 y hy z hz
    · exact (h1 y hy).symm
    · exact h1 z hz
    · exact Cmp.refl _

/-- **Alternating links.** If the faces comparable with `x` are `a 0, b 0, a 1, b 1, …`, where
`a i` is comparable exactly with `b i` and `b (i - 1)`, then the link of `x` in the subdivision
is a cycle. -/
theorem isCycleComplex_link_sd {x : Face K} {n : ℕ} (a b : Fin (n + 2) → Face K)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (hax : ∀ i, a i ≠ x) (hbx : ∀ i, b i ≠ x)
    (hcomp : ∀ y, y ≠ x → Cmp x y → ∃ i, y = a i ∨ y = b i)
    (hxa : ∀ i, Cmp x (a i)) (hxb : ∀ i, Cmp x (b i))
    (haa : ∀ i j, Cmp (a i) (a j) → i = j) (hbb : ∀ i j, Cmp (b i) (b j) → i = j)
    (hab' : ∀ i j, Cmp (a i) (b j) ↔ (i = j ∨ i = j + 1)) :
    IsCycleComplex (link (Sd K) {x}) := by
  refine HananiTutteGenusThree.Ribbon.alternating_cycle a b ha hb hab _ fun s => ?_
  rw [mem_link_sd]
  constructor
  · rintro ⟨hne, hx, h1, h2⟩
    have htype : ∀ y ∈ s, ∃ i, y = a i ∨ y = b i := fun y hy =>
      hcomp y (fun h => hx (h ▸ hy)) (h1 y hy)
    -- every element of `s` is `a i` or `b j` for one pair `(i, j)` with `a i, b j` comparable
    obtain ⟨i, j, hij, hs⟩ : ∃ i j, (i = j ∨ i = j + 1) ∧ ∀ z ∈ s, z = a i ∨ z = b j := by
      obtain ⟨y₀, hy₀⟩ := hne
      obtain ⟨k, hk | hk⟩ := htype y₀ hy₀
      · by_cases hB : ∃ j, b j ∈ s
        · obtain ⟨j, hj⟩ := hB
          refine ⟨k, j, (hab' k j).1 (hk ▸ h2 _ hy₀ _ hj), fun z hz => ?_⟩
          obtain ⟨l, hl | hl⟩ := htype z hz
          · exact Or.inl (by rw [hl, haa l k (hl ▸ hk ▸ h2 z hz y₀ hy₀)])
          · exact Or.inr (by rw [hl, hbb l j (hl ▸ h2 z hz _ hj)])
        · refine ⟨k, k, Or.inl rfl, fun z hz => ?_⟩
          obtain ⟨l, hl | hl⟩ := htype z hz
          · exact Or.inl (by rw [hl, haa l k (hl ▸ hk ▸ h2 z hz y₀ hy₀)])
          · exact absurd ⟨l, hl ▸ hz⟩ hB
      · by_cases hA : ∃ i, a i ∈ s
        · obtain ⟨i, hi⟩ := hA
          refine ⟨i, k, (hab' i k).1 (hk ▸ h2 _ hi _ hy₀), fun z hz => ?_⟩
          obtain ⟨l, hl | hl⟩ := htype z hz
          · exact Or.inl (by rw [hl, haa l i (hl ▸ h2 z hz _ hi)])
          · exact Or.inr (by rw [hl, hbb l k (hl ▸ hk ▸ h2 z hz y₀ hy₀)])
        · refine ⟨k, k, Or.inl rfl, fun z hz => ?_⟩
          obtain ⟨l, hl | hl⟩ := htype z hz
          · exact absurd ⟨l, hl ▸ hz⟩ hA
          · exact Or.inr (by rw [hl, hbb l k (hl ▸ hk ▸ h2 z hz y₀ hy₀)])
    refine ⟨hne, ?_⟩
    rcases hij with rfl | rfl
    · refine ⟨i, Or.inl fun z hz => ?_⟩
      rcases hs z hz with h | h <;> simp [h]
    · refine ⟨j, Or.inr fun z hz => ?_⟩
      rcases hs z hz with h | h <;> simp [h]
  · rintro ⟨hne, i, hi | hi⟩
    · have hs : ∀ z ∈ s, z = a i ∨ z = b i := fun z hz => by simpa using hi hz
      refine ⟨hne, fun hx => ?_, fun y hy => ?_, fun y hy z hz => ?_⟩
      · rcases hs x hx with h | h
        · exact hax i h.symm
        · exact hbx i h.symm
      · rcases hs y hy with rfl | rfl
        · exact hxa i
        · exact hxb i
      · have hc := (hab' i i).2 (Or.inl rfl)
        rcases hs y hy with rfl | rfl <;> rcases hs z hz with rfl | rfl
        · exact Cmp.refl _
        · exact hc
        · exact hc.symm
        · exact Cmp.refl _
    · have hs : ∀ z ∈ s, z = b i ∨ z = a (i + 1) := fun z hz => by simpa using hi hz
      refine ⟨hne, fun hx => ?_, fun y hy => ?_, fun y hy z hz => ?_⟩
      · rcases hs x hx with h | h
        · exact hbx i h.symm
        · exact hax _ h.symm
      · rcases hs y hy with rfl | rfl
        · exact hxb i
        · exact hxa _
      · have hc := (hab' (i + 1) i).2 (Or.inr rfl)
        rcases hs y hy with rfl | rfl <;> rcases hs z hz with rfl | rfl
        · exact Cmp.refl _
        · exact hc.symm
        · exact hc
        · exact Cmp.refl _

/-! ### Faces at a vertex of a triangulated surface -/

theorem subset_pair_cases {t : Finset ι} {p q : ι} (h : t ⊆ {p, q}) (hne : t.Nonempty) :
    t = {p} ∨ t = {q} ∨ t = {p, q} := by
  have key : t = ({p, q} : Finset ι).filter (· ∈ t) := by
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun hz => ⟨h hz, hz⟩, fun hz => hz.2⟩
  rw [key] at hne ⊢
  by_cases hp : p ∈ t <;> by_cases hq : q ∈ t <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hp, hq] at hne ⊢

theorem fin_add_one_add_one_ne {m : ℕ} (j : Fin (m + 3)) : j + 1 + 1 ≠ j := by
  intro h
  have e : j - 1 = j + 1 := by
    calc j - 1 = (j + 1 + 1) - 1 := by rw [h]
      _ = j + 1 := by abel
  exact fin_sub_one_ne_add_one j e

/-- The faces of a triangulated surface at a vertex `v`: `{v}`, the edges `{v, c j}` and the
triangles `{v, c j, c (j + 1)}`, where `c` runs around the link of `v`. -/
theorem exists_star (hK : IsTriangulatedSurface K) {v : ι} (hv : ({v} : Finset ι) ∈ K) :
    ∃ (m : ℕ) (c : Fin (m + 3) → ι), Function.Injective c ∧ (∀ j, c j ≠ v) ∧
      (∀ j, ({v, c j} : Finset ι) ∈ K) ∧ (∀ j, ({v, c j, c (j + 1)} : Finset ι) ∈ K) ∧
      ∀ y ∈ K, v ∈ y → y = {v} ∨ ∃ j, y = {v, c j} ∨ y = {v, c j, c (j + 1)} := by
  obtain ⟨m, c, hc, hL⟩ := hK.2 v hv
  have hedge : ∀ j, ({c j, c (j + 1)} : Finset ι) ∈ link K {v} := fun j =>
    (hL _).2 ⟨by simp, j, subset_rfl⟩
  have hvert : ∀ j, ({c j} : Finset ι) ∈ link K {v} := fun j =>
    (hL _).2 ⟨by simp, j, by simp⟩
  have hne : ∀ j, c j ≠ v := fun j h => by
    have := (mem_link.1 (hvert j)).2.1
    rw [Finset.disjoint_singleton] at this
    exact this h
  refine ⟨m, c, hc, hne, fun j => ?_, fun j => ?_, fun y hy hvy => ?_⟩
  · have := (mem_link.1 (hvert j)).2.2
    rwa [Finset.singleton_union, Finset.pair_comm] at this
  · have := (mem_link.1 (hedge j)).2.2
    convert this using 1
    ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  · by_cases hyv : y = {v}
    · exact Or.inl hyv
    right
    have hne' : (y.erase v).Nonempty := by
      obtain ⟨z, hz, hzv⟩ : ∃ z ∈ y, z ≠ v := by
        by_contra h
        apply hyv
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hvy, fun z hz => ?_⟩
        by_contra hzv
        exact h ⟨z, hz, hzv⟩
      exact ⟨z, Finset.mem_erase.2 ⟨hzv, hz⟩⟩
    have hlk : y.erase v ∈ link K {v} := by
      rw [mem_link_nonempty]
      refine ⟨hne', by simp, ?_⟩
      rwa [Finset.union_comm, Finset.singleton_union, Finset.insert_erase hvy]
    obtain ⟨-, j, hj⟩ := (hL _).1 hlk
    have hy : y = insert v (y.erase v) := (Finset.insert_erase hvy).symm
    rcases subset_pair_cases hj hne' with h | h | h
    · exact ⟨j, Or.inl (by rw [hy, h])⟩
    · exact ⟨j + 1, Or.inl (by rw [hy, h])⟩
    · exact ⟨j, Or.inr (by rw [hy, h])⟩

theorem fin_sub_one_ne {m : ℕ} (j : Fin (m + 3)) : j - 1 ≠ j := by
  have := fin_ne_add_one (j - 1)
  rwa [sub_add_cancel] at this

theorem card_triple {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

theorem face_mem_of_subset {σ τ : Finset ι} (hτ : τ ∈ K) (h : σ ⊆ τ) (hne : σ.Nonempty) :
    σ ∈ K :=
  (K.isRelLowerSet_faces hτ).2 h hne

/-! ### The link of a vertex of `K` in the subdivision -/

theorem link_vertex_sd (hK : IsTriangulatedSurface K) {v : ι} (hv : ({v} : Finset ι) ∈ K) :
    IsCycleComplex (link (Sd K) {(⟨{v}, hv⟩ : Face K)}) := by
  obtain ⟨m, c, hc, hcv, hE, hT, hstar⟩ := exists_star hK hv
  have hcc : ∀ j, c j ≠ c (j + 1) := fun j h => fin_ne_add_one j (hc h)
  have hEc : ∀ j, ({v, c j} : Finset ι).card = 2 := fun j => Finset.card_pair (hcv j).symm
  have hTc : ∀ j, ({v, c j, c (j + 1)} : Finset ι).card = 3 := fun j =>
    card_triple (hcv j).symm (hcv (j + 1)).symm (hcc j)
  obtain ⟨a, ha⟩ : ∃ a : Fin (m + 3) → Face K, ∀ j, (a j : Finset ι) = {v, c j} :=
    ⟨fun j => ⟨{v, c j}, hE j⟩, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin (m + 3) → Face K, ∀ j, (b j : Finset ι) = {v, c j, c (j + 1)} :=
    ⟨fun j => ⟨{v, c j, c (j + 1)}, hT j⟩, fun _ => rfl⟩
  have hcard : ∀ y z : Face K, y = z → (y : Finset ι).card = (z : Finset ι).card :=
    fun y z h => by rw [h]
  have memT : ∀ i j, c i ∈ (b j : Finset ι) → i = j ∨ i = j + 1 := by
    intro i j h
    rw [hb] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact absurd h (hcv i)
    · exact Or.inl (hc h)
    · exact Or.inr (hc h)
  have memE : ∀ i j, c i ∈ (a j : Finset ι) → i = j := by
    intro i j h
    rw [ha] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.elim (fun h' => absurd h' (hcv i)) (fun h' => hc h')
  have haa : ∀ i j, Cmp (a i) (a j) → i = j := by
    intro i j h
    rcases h with h | h
    · exact memE i j (h (by rw [ha]; simp))
    · exact (memE j i (h (by rw [ha]; simp))).symm
  have hbb' : ∀ i j, (b i : Finset ι) ⊆ b j → i = j := by
    intro i j h
    have h1 := memT i j (h (by rw [hb]; simp))
    have h2 := memT (i + 1) j (h (by rw [hb]; simp))
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · exact absurd (by rw [h1] at h2; exact h2) (fin_add_one_add_one_ne j)
      · exact add_right_cancel h2
  have hbb : ∀ i j, Cmp (b i) (b j) → i = j := fun i j h =>
    h.elim (hbb' i j) (fun h' => (hbb' j i h').symm)
  have hab' : ∀ i j, Cmp (a i) (b j) ↔ (i = j ∨ i = j + 1) := by
    intro i j
    constructor
    · rintro (h | h)
      · exact memT i j (h (by rw [ha]; simp))
      · have := Finset.card_le_card h
        rw [ha, hb, hEc, hTc] at this
        omega
    · rintro (rfl | rfl)
      · left; rw [ha, hb]; intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · left; rw [ha, hb]; intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  refine isCycleComplex_link_sd (n := m + 1) a b
    (fun i j h => haa i j (h ▸ Cmp.refl _)) (fun i j h => hbb i j (h ▸ Cmp.refl _))
    (fun i j h => by have := hcard _ _ h; rw [ha, hb, hEc, hTc] at this; omega)
    (fun i h => by have := hcard _ _ h; rw [ha, hEc] at this; simp at this)
    (fun i h => by have := hcard _ _ h; rw [hb, hTc] at this; simp at this)
    (fun y hyx hxy => ?_) (fun i => Or.inl (by rw [ha]; simp)) (fun i => Or.inl (by rw [hb]; simp))
    haa hbb hab'
  have hvy : v ∈ (y : Finset ι) := by
    rcases hxy with h | h
    · exact h (by simp)
    · exfalso
      apply hyx
      apply Subtype.ext
      obtain ⟨z, hz⟩ := (K.isRelLowerSet_faces y.2).1
      have hzv := h hz
      simp only [Finset.mem_singleton] at hzv
      subst hzv
      exact Finset.Subset.antisymm h (Finset.singleton_subset_iff.2 hz)
  rcases hstar y.1 y.2 hvy with h | ⟨j, h | h⟩
  · exact absurd (Subtype.ext h) hyx
  · exact ⟨j, Or.inl (Subtype.ext (h.trans (ha j).symm))⟩
  · exact ⟨j, Or.inr (Subtype.ext (h.trans (hb j).symm))⟩

/-! ### The link of an edge of `K` in the subdivision -/

theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

theorem link_edge_sd (hK : IsTriangulatedSurface K) {u w : ι} (huw : u ≠ w)
    (he : ({u, w} : Finset ι) ∈ K) :
    IsCycleComplex (link (Sd K) {(⟨{u, w}, he⟩ : Face K)}) := by
  have hu : ({u} : Finset ι) ∈ K := face_mem_of_subset he (by simp) (by simp)
  have hw : ({w} : Finset ι) ∈ K := face_mem_of_subset he (by simp) (by simp)
  obtain ⟨m, c, hc, hcv, hE, hT, hstar⟩ := exists_star hK hu
  have hcc : ∀ k, c k ≠ c (k + 1) := fun k h => fin_ne_add_one k (hc h)
  obtain ⟨j, hj⟩ : ∃ j, w = c j := by
    rcases hstar _ he (by simp) with h | ⟨j, h | h⟩
    · have := Finset.card_pair huw
      rw [h] at this; simp at this
    · refine ⟨j, ?_⟩
      have : w ∈ ({u, c j} : Finset ι) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left (Ne.symm huw)
    · have h1 := Finset.card_pair huw
      rw [h, card_triple (hcv j).symm (hcv (j + 1)).symm (hcc j)] at h1
      omega
  have hT' : ({u, c (j - 1), c j} : Finset ι) ∈ K := by
    have := hT (j - 1); rwa [sub_add_cancel] at this
  have hcj1 : c (j + 1) ≠ c (j - 1) := fun h => fin_sub_one_ne_add_one j (hc h).symm
  have hcj2 : c (j - 1) ≠ c j := fun h => fin_sub_one_ne j (hc h)
  have hc3 : ({u, c j, c (j + 1)} : Finset ι).card = 3 :=
    card_triple (hcv j).symm (hcv (j + 1)).symm (hcc j)
  have hc3' : ({u, c (j - 1), c j} : Finset ι).card = 3 :=
    card_triple (hcv (j - 1)).symm (hcv j).symm hcj2
  have hc2 : ({u, w} : Finset ι).card = 2 := Finset.card_pair huw
  obtain ⟨a, ha0, ha1⟩ : ∃ a : Fin 2 → Face K, (a 0 : Finset ι) = {u} ∧
      (a 1 : Finset ι) = {w} := ⟨![⟨{u}, hu⟩, ⟨{w}, hw⟩], rfl, rfl⟩
  obtain ⟨b, hb0, hb1⟩ : ∃ b : Fin 2 → Face K, (b 0 : Finset ι) = {u, c j, c (j + 1)} ∧
      (b 1 : Finset ι) = {u, c (j - 1), c j} := ⟨![⟨_, hT j⟩, ⟨_, hT'⟩], rfl, rfl⟩
  have hcard : ∀ y z : Face K, y = z → (y : Finset ι).card = (z : Finset ι).card :=
    fun y z h => by rw [h]
  have hb01 : ¬Cmp (b 0) (b 1) := by
    rintro (h | h)
    · have := h (show c (j + 1) ∈ (b 0 : Finset ι) by rw [hb0]; simp)
      rw [hb1] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h' | h'
      · exact hcv _ h'
      · exact hcj1 h'
      · exact hcc j h'.symm
    · have := h (show c (j - 1) ∈ (b 1 : Finset ι) by rw [hb1]; simp)
      rw [hb0] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h' | h'
      · exact hcv _ h'
      · exact hcj2 h'
      · exact hcj1 h'.symm
  have ha01 : ¬Cmp (a 0) (a 1) := by
    rintro (h | h)
    · have := h (show u ∈ (a 0 : Finset ι) by rw [ha0]; simp)
      rw [ha1] at this; simp at this; exact huw this
    · have := h (show w ∈ (a 1 : Finset ι) by rw [ha1]; simp)
      rw [ha0] at this; simp at this; exact huw this.symm
  have haa : ∀ i k, Cmp (a i) (a k) → i = k := by
    intro i k h
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl
    · rfl
    · exact absurd h ha01
    · exact absurd h.symm ha01
    · rfl
  have hbb : ∀ i k, Cmp (b i) (b k) → i = k := by
    intro i k h
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl
    · rfl
    · exact absurd h hb01
    · exact absurd h.symm hb01
    · rfl
  have hwb : ∀ k, Cmp (a 1) (b k) := by
    intro k
    rcases fin_two_cases k with rfl | rfl
    · left; rw [ha1, hb0, hj]; simp
    · left; rw [ha1, hb1, hj]; simp
  have hub : ∀ k, Cmp (a 0) (b k) := by
    intro k
    rcases fin_two_cases k with rfl | rfl
    · left; rw [ha0, hb0]; simp
    · left; rw [ha0, hb1]; simp
  have hab' : ∀ i k, Cmp (a i) (b k) ↔ (i = k ∨ i = k + 1) := by
    intro i k
    have hr : i = k ∨ i = k + 1 := by
      rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl <;> decide
    simp only [hr, iff_true]
    rcases fin_two_cases i with rfl | rfl
    · exact hub k
    · exact hwb k
  have hbcard : ∀ k, (b k : Finset ι).card = 3 := by
    intro k; rcases fin_two_cases k with rfl | rfl
    · rw [hb0, hc3]
    · rw [hb1, hc3']
  have hacard : ∀ k, (a k : Finset ι).card = 1 := by
    intro k; rcases fin_two_cases k with rfl | rfl
    · rw [ha0]; simp
    · rw [ha1]; simp
  refine isCycleComplex_link_sd (n := 0) a b
    (fun i k h => haa i k (h ▸ Cmp.refl _)) (fun i k h => hbb i k (h ▸ Cmp.refl _))
    (fun i k h => by have := hcard _ _ h; rw [hacard, hbcard] at this; omega)
    (fun i h => by have := hcard _ _ h; rw [hacard] at this; simp [hc2] at this)
    (fun i h => by have := hcard _ _ h; rw [hbcard] at this; simp [hc2] at this)
    (fun y hyx hxy => ?_)
    (fun i => by
      rcases fin_two_cases i with rfl | rfl
      · right; rw [ha0]; simp
      · right; rw [ha1]; simp)
    (fun i => by
      rcases fin_two_cases i with rfl | rfl
      · left; show ({u, w} : Finset ι) ⊆ (b 0 : Finset ι); rw [hb0, hj]
        intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · left; show ({u, w} : Finset ι) ⊆ (b 1 : Finset ι); rw [hb1, hj]
        intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    haa hbb hab'
  rcases hxy with h | h
  · -- `y` contains the edge
    have huy : u ∈ (y : Finset ι) := h (by simp)
    have hwy : w ∈ (y : Finset ι) := h (by simp)
    rcases hstar y.1 y.2 huy with h' | ⟨k, h' | h'⟩
    · rw [h'] at hwy; simp at hwy; exact absurd hwy.symm huw
    · exfalso; apply hyx; apply Subtype.ext
      rw [h'] at hwy ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwy
      rcases hwy with h'' | h''
      · exact absurd h''.symm huw
      · show {u, c k} = {u, w}; rw [h'']
    · rw [h', hj] at hwy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwy
      rcases hwy with h'' | h'' | h''
      · exact absurd h'' (hcv j)
      · have := hc h''; subst this
        exact ⟨0, Or.inr (Subtype.ext (h'.trans hb0.symm))⟩
      · have hk : k = j - 1 := by rw [hc h'']; simp
        subst hk
        refine ⟨1, Or.inr (Subtype.ext (h'.trans (hb1.trans ?_).symm))⟩
        rw [sub_add_cancel]
  · -- `y` is a vertex of the edge
    obtain ⟨z, hz⟩ := (K.isRelLowerSet_faces y.2).1
    rcases subset_pair_cases h ⟨z, hz⟩ with h' | h' | h'
    · exact ⟨0, Or.inl (Subtype.ext (h'.trans ha0.symm))⟩
    · exact ⟨1, Or.inl (Subtype.ext (h'.trans ha1.symm))⟩
    · exact absurd (Subtype.ext h') hyx

/-! ### The link of a triangle of `K` in the subdivision -/

theorem fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

theorem link_triangle_sd (hK : IsTriangulatedSurface K) (e : Fin 3 → ι)
    (he : Function.Injective e) (ht : ({e 0, e 1, e 2} : Finset ι) ∈ K) :
    IsCycleComplex (link (Sd K) {(⟨{e 0, e 1, e 2}, ht⟩ : Face K)}) := by
  have hmem : ∀ i, e i ∈ ({e 0, e 1, e 2} : Finset ι) := fun i => by
    rcases fin_three_cases i with rfl | rfl | rfl <;> simp
  have hne : ∀ i, e i ≠ e (i + 1) := fun i h => by
    have := he h
    rcases fin_three_cases i with rfl | rfl | rfl <;> revert this <;> decide
  have h3 : ({e 0, e 1, e 2} : Finset ι).card = 3 :=
    card_triple (fun h => by have := he h; revert this; decide)
      (fun h => by have := he h; revert this; decide)
      (fun h => by have := he h; revert this; decide)
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → Face K, ∀ i, (a i : Finset ι) = {e i} :=
    ⟨fun i => ⟨{e i}, face_mem_of_subset ht (by simp [hmem i]) (by simp)⟩, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → Face K, ∀ i, (b i : Finset ι) = {e i, e (i + 1)} :=
    ⟨fun i => ⟨{e i, e (i + 1)}, face_mem_of_subset ht
      (Finset.insert_subset_iff.2 ⟨hmem _, Finset.singleton_subset_iff.2 (hmem _)⟩)
      (by simp)⟩, fun _ => rfl⟩
  have hcard : ∀ y z : Face K, y = z → (y : Finset ι).card = (z : Finset ι).card :=
    fun y z h => by rw [h]
  have hac : ∀ i, (a i : Finset ι).card = 1 := fun i => by rw [ha]; simp
  have hbc : ∀ i, (b i : Finset ι).card = 2 := fun i => by rw [hb]; exact Finset.card_pair (hne i)
  have hmemb : ∀ i k, e i ∈ (b k : Finset ι) ↔ i = k ∨ i = k + 1 := by
    intro i k
    rw [hb]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inl (he h)
      · exact Or.inr (he h)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have haa : ∀ i k, Cmp (a i) (a k) → i = k := by
    intro i k h
    rcases h with h | h
    · have := h (show e i ∈ (a i : Finset ι) by rw [ha]; simp)
      rw [ha] at this; simp at this; exact he this
    · have := h (show e k ∈ (a k : Finset ι) by rw [ha]; simp)
      rw [ha] at this; simp at this; exact (he this).symm
  have hbb' : ∀ i k, (b i : Finset ι) ⊆ b k → i = k := by
    intro i k h
    have h1 := (hmemb i k).1 (h (by rw [hb]; simp))
    have h2 := (hmemb (i + 1) k).1 (h (by rw [hb]; simp))
    revert h1 h2
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases k with rfl | rfl | rfl <;> decide
  have hbb : ∀ i k, Cmp (b i) (b k) → i = k := fun i k h =>
    h.elim (hbb' i k) (fun h' => (hbb' k i h').symm)
  have hab' : ∀ i k, Cmp (a i) (b k) ↔ (i = k ∨ i = k + 1) := by
    intro i k
    constructor
    · rintro (h | h)
      · exact (hmemb i k).1 (h (by rw [ha]; simp))
      · have := Finset.card_le_card h
        rw [hac, hbc] at this
        omega
    · intro h
      left
      rw [ha]
      exact Finset.singleton_subset_iff.2 ((hmemb i k).2 h)
  refine isCycleComplex_link_sd (n := 1) a b
    (fun i k h => haa i k (h ▸ Cmp.refl _)) (fun i k h => hbb i k (h ▸ Cmp.refl _))
    (fun i k h => by have := hcard _ _ h; rw [hac, hbc] at this; omega)
    (fun i h => by have := hcard _ _ h; rw [hac] at this; simp [h3] at this)
    (fun i h => by have := hcard _ _ h; rw [hbc] at this; simp [h3] at this)
    (fun y hyx hxy => ?_)
    (fun i => Or.inr (by rw [ha]; exact Finset.singleton_subset_iff.2 (hmem i)))
    (fun i => Or.inr (by
      rw [hb]; exact Finset.insert_subset_iff.2 ⟨hmem _, Finset.singleton_subset_iff.2 (hmem _)⟩))
    haa hbb hab'
  rcases hxy with h | h
  · exfalso
    apply hyx
    apply Subtype.ext
    have hle := hK.card_le y.2
    exact (Finset.eq_of_subset_of_card_le h (by rw [h3]; exact hle)).symm
  · obtain ⟨z, hz⟩ := (K.isRelLowerSet_faces y.2).1
    have key : (y : Finset ι) = ({e 0, e 1, e 2} : Finset ι).filter (· ∈ (y : Finset ι)) := by
      ext w
      simp only [Finset.mem_filter]
      exact ⟨fun hw => ⟨h hw, hw⟩, fun hw => hw.2⟩
    have hzy := hz
    rw [key] at hz
    by_cases h0 : e 0 ∈ (y : Finset ι) <;> by_cases h1 : e 1 ∈ (y : Finset ι) <;>
      by_cases h2 : e 2 ∈ (y : Finset ι) <;>
      simp only [Finset.filter_insert, Finset.filter_singleton, h0, h1, h2, ↓reduceIte] at key hz
    · exact absurd (Subtype.ext key) hyx
    · exact ⟨0, Or.inr (Subtype.ext (key.trans (hb 0).symm))⟩
    · refine ⟨2, Or.inr (Subtype.ext (key.trans ?_))⟩
      rw [hb]
      exact Finset.pair_comm _ _
    · exact ⟨0, Or.inl (Subtype.ext (key.trans (ha 0).symm))⟩
    · exact ⟨1, Or.inr (Subtype.ext (key.trans (hb 1).symm))⟩
    · exact ⟨1, Or.inl (Subtype.ext (key.trans (ha 1).symm))⟩
    · exact ⟨2, Or.inl (Subtype.ext (key.trans (ha 2).symm))⟩
    · simp at hz

/-! ### The subdivision is a triangulated surface -/

theorem finite_face (hK : IsTriangulatedSurface K) : Finite (Face K) := by
  have : Finite K.faces := hK.1.to_subtype
  exact Finite.of_injective (fun σ : Face K => (⟨σ.1, σ.2⟩ : K.faces))
    (fun _ _ h => Subtype.ext (congrArg Subtype.val h))

/-- **The barycentric subdivision of a triangulated closed surface is a triangulated closed
surface.** -/
theorem isTriangulatedSurface_sd (hK : IsTriangulatedSurface K) :
    IsTriangulatedSurface (Sd K) := by
  have := finite_face hK
  refine ⟨Set.toFinite _, fun x _ => ?_⟩
  obtain ⟨σ, hσ⟩ := x
  have hne := (K.isRelLowerSet_faces hσ).1
  have hle := hK.card_le hσ
  have h1 : 1 ≤ σ.card := Finset.card_pos.2 hne
  rcases (by omega : σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3) with h | h | h
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
    exact link_vertex_sd hK hσ
  · obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.1 h
    exact link_edge_sd hK huw hσ
  · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 h
    have he : Function.Injective (![p, q, r] : Fin 3 → ι) := by
      intro i k hik
      rcases fin_three_cases i with rfl | rfl | rfl <;>
        rcases fin_three_cases k with rfl | rfl | rfl <;> simp_all
    exact link_triangle_sd hK ![p, q, r] he hσ

theorem pair_mem_sd {y z : Face K} (h : Cmp y z) : ({y, z} : Finset (Face K)) ∈ Sd K := by
  rw [mem_sd]
  refine ⟨by simp, fun a ha b hb => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Cmp.refl _
  · exact h
  · exact h.symm
  · exact Cmp.refl _

/-- **The barycentric subdivision of a connected complex is connected.** -/
theorem isConnectedComplex_sd (hc : IsConnectedComplex K) : IsConnectedComplex (Sd K) := by
  have hsing : ∀ y : Face K, ({y} : Finset (Face K)) ∈ Sd K := fun y => by
    rw [mem_sd]; exact ⟨by simp, fun a ha b hb => by simp at ha hb; rw [ha, hb]; exact Cmp.refl _⟩
  let R := fun a b : Face K => ({a, b} : Finset (Face K)) ∈ Sd K
  -- a face is joined to each of its vertices
  have hvert : ∀ (y : Face K) (v : ι) (hv : v ∈ (y : Finset ι)),
      Relation.ReflTransGen R y ⟨{v}, face_mem_of_subset y.2 (by simp [hv]) (by simp)⟩ :=
    fun y v hv => .single (pair_mem_sd (Or.inr (by simp [hv])))
  -- vertices joined in `K` are joined in the subdivision
  have hpath : ∀ u w : ι, Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) u w →
      ∀ (hu : ({u} : Finset ι) ∈ K) (hw : ({w} : Finset ι) ∈ K),
        Relation.ReflTransGen R ⟨{u}, hu⟩ ⟨{w}, hw⟩ := by
    intro u w h
    induction h with
    | refl => intro _ _; exact .refl
    | tail _ hst ih =>
      rename_i s t _
      intro hu ht
      have hs : ({s} : Finset ι) ∈ K := face_mem_of_subset hst (by simp) (by simp)
      refine (ih hu hs).trans ?_
      let E : Face K := ⟨{s, t}, hst⟩
      have h1 : R ⟨{s}, hs⟩ E := pair_mem_sd (Or.inl (show ({s} : Finset ι) ⊆ {s, t} by simp))
      have h2 : R E ⟨{t}, ht⟩ := pair_mem_sd (Or.inr (show ({t} : Finset ι) ⊆ {s, t} by simp))
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single h1) h2
  obtain ⟨v₀, hv₀⟩ := hc.1
  have hvert' : ∀ (y : Face K) (v : ι) (hv : v ∈ (y : Finset ι)),
      Relation.ReflTransGen R ⟨{v}, face_mem_of_subset y.2 (by simp [hv]) (by simp)⟩ y :=
    fun y v hv => .single (pair_mem_sd (Or.inl (by simp [hv])))
  refine ⟨⟨⟨{v₀}, hv₀⟩, hsing _⟩, fun x y _ _ => ?_⟩
  obtain ⟨u, hu⟩ := (K.isRelLowerSet_faces x.2).1
  obtain ⟨w, hw⟩ := (K.isRelLowerSet_faces y.2).1
  have hu' : ({u} : Finset ι) ∈ K := face_mem_of_subset x.2 (by simp [hu]) (by simp)
  have hw' : ({w} : Finset ι) ∈ K := face_mem_of_subset y.2 (by simp [hw]) (by simp)
  exact ((hvert x u hu).trans (hpath u w (hc.2 u w hu' hw') hu' hw')).trans (hvert' y w hw)

/-! ### Invariants by the classification -/

/-- **The barycentric subdivision of a connected triangulated closed surface**: it is a
connected triangulated closed surface, its polyhedron is homeomorphic to that of `K`, and it has
the Euler characteristic of `K` and is orientable if and only if `K` is. -/
theorem sd_invariants (K : AbstractSimplicialComplex ι)
    (hK : IsTriangulatedSurface K.toPreAbstractSimplicialComplex)
    (hc : IsConnectedComplex K.toPreAbstractSimplicialComplex) :
    IsTriangulatedSurface (Sd K.toPreAbstractSimplicialComplex) ∧
      IsConnectedComplex (Sd K.toPreAbstractSimplicialComplex) ∧
      Nonempty (TopComb.Nerve.Poly (Sd K.toPreAbstractSimplicialComplex) ≃ₜ
        TopComb.Nerve.Poly K.toPreAbstractSimplicialComplex) ∧
      (Sd K.toPreAbstractSimplicialComplex).eulerChar = K.toPreAbstractSimplicialComplex.eulerChar ∧
      (IsOrientable (Sd K.toPreAbstractSimplicialComplex) ↔
        IsOrientable K.toPreAbstractSimplicialComplex) := by
  have hS := isTriangulatedSurface_sd hK
  have hSc := isConnectedComplex_sd hc
  have e : TopComb.Nerve.Poly (Sd K.toPreAbstractSimplicialComplex) ≃ₜ
      TopComb.Nerve.Poly K.toPreAbstractSimplicialComplex :=
    (TopComb.Nerve.realizationHomeomorph _).symm.trans
      (K.barycentricSubdivisionRealizationHomeomorph.trans (TopComb.Nerve.realizationHomeomorph K))
  exact ⟨hS, hSc, ⟨e⟩, (hS.nonempty_homeomorph_iff hSc hK hc).1 ⟨e⟩⟩

/-! ### Triangulations of the closed orientable surface of genus `g` -/

/-- A triangulation of the closed orientable surface of genus `g`: a connected, orientable
triangulated closed surface with Euler characteristic `2 - 2g` whose polyhedron is homeomorphic
to `WordSpace (SurfaceType.orientable g).word`. -/
def IsGenusTriangulation (g : ℕ) {V : Type} [DecidableEq V] (K : AbstractSimplicialComplex V) :
    Prop :=
  IsTriangulatedSurface K.toPreAbstractSimplicialComplex ∧
    IsConnectedComplex K.toPreAbstractSimplicialComplex ∧
    IsOrientable K.toPreAbstractSimplicialComplex ∧
    K.toPreAbstractSimplicialComplex.eulerChar = 2 - 2 * (g : ℤ) ∧
    Nonempty (TopComb.Nerve.Poly K.toPreAbstractSimplicialComplex ≃ₜ
      WordSpace (SurfaceType.orientable g).word)

/-- **Subdivision preserves triangulations of the surface of genus `g`.** -/
theorem IsGenusTriangulation.sd {g : ℕ} {V : Type} [DecidableEq V]
    {K : AbstractSimplicialComplex V} (h : IsGenusTriangulation g K) :
    IsGenusTriangulation g
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex) := by
  obtain ⟨hK, hc, ho, hχ, ⟨e⟩⟩ := h
  obtain ⟨hS, hSc, ⟨e'⟩, hχ', ho'⟩ := sd_invariants K hK hc
  exact ⟨hS, hSc, ho'.2 ho, hχ'.trans hχ, ⟨e'.trans e⟩⟩

/-- **Every closed orientable surface has a triangulation**, by a finite abstract simplicial
complex (the capped ribbon surface of a dipole). -/
theorem exists_isGenusTriangulation (g : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (K : AbstractSimplicialComplex V),
      IsGenusTriangulation g K := by
  have : NeZero (2 * g + 2) := ⟨by omega⟩
  have h := dipole_hyp (2 * g + 2) (by omega)
  let R := ribbonOfRotation h
  have hχ : R.surface.eulerChar = 2 - 2 * (g : ℤ) := by
    rw [eulerChar_ribbonOfRotation h, faceCount_dipole (2 * g + 2) ⟨g + 1, by ring⟩,
      ZMod.card, ZMod.card]
    push_cast
    ring
  have hc : ∀ x y : ZMod 2, Relation.ReflTransGen
      (fun a b => ∃ d, R.vertex d = a ∧ R.vertex (R.rev d) = b) x y := by
    intro x y
    rcases zmod2_cases y x with rfl | rfl
    · exact .refl
    · exact .single ⟨(0, x), rfl, rfl⟩
  let K : AbstractSimplicialComplex _ := { R.surface with singleton_mem := R.singleton_mem_surface }
  exact ⟨_, inferInstance, inferInstance, K, R.isTriangulatedSurface,
    R.connected_of_ribbon_connected hc, R.isOrientable, hχ,
    R.nonempty_homeomorph_orientable_surface hc g hχ⟩

end HananiTutteGenusThree.Embedding
