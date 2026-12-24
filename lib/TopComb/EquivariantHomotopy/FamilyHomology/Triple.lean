module

public import TopComb.EquivariantHomotopy.FamilyHomology.Theory

/-!
# The exact sequence of a triple

For `G`-subspaces `A ⊆ B` of a `G`-space `Z` every equivariant homology theory `h` for the
topological group `G` has a long exact sequence
`⋯ → h_q(B, A) → h_q(Z, A) → h_q(Z, B) → h_{q-1}(B, A) → ⋯`, natural in `(Z, B, A)`.

* `exact_triple_middle`, `exact_triple_right`, `exact_triple_left`: the diagram chase, for abelian
  groups;
* `GHomologyTheory.tripleδ`: the connecting homomorphism `h_{q+1}(Z, B) → h_q(B) → h_q(B, A)`;
* `GHomologyTheory.exact_tripleδ_incl`, `exact_incl_proj`, `exact_proj_tripleδ`: exactness;
* `GHomologyTheory.subsingleton_of_sub_eq_top`: `h_q(X, X) = 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

universe v u

section Algebra

/-! ### The diagram chase -/

variable {A B Z BA ZA ZB A' B' Z' BA' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup Z]
  [AddCommGroup BA] [AddCommGroup ZA] [AddCommGroup ZB] [AddCommGroup A'] [AddCommGroup B']
  [AddCommGroup Z'] [AddCommGroup BA']

/-- Exactness of the sequence of a triple at `h_q(Z, A)`. Primes denote degree `q - 1`. -/
theorem exact_triple_middle {ii : B →+ Z} {jBA : B →+ BA} {jZA : Z →+ ZA} {jZB : Z →+ ZB}
    {i' : A' →+ B'} {dBA : BA →+ A'} {dZA : ZA →+ A'} {dZB : ZB →+ B'} {α : BA →+ ZA}
    {β : ZA →+ ZB} (hB : Exact ii jZB) (hZA : Exact jZA dZA) (hA' : Exact dBA i')
    (h1 : ∀ b, α (jBA b) = jZA (ii b)) (h2 : ∀ z, β (jZA z) = jZB z) (h3 : ∀ x, dZA (α x) = dBA x)
    (h4 : ∀ x, dZB (β x) = i' (dZA x)) (h0 : ∀ x, β (α x) = 0) : Exact α β := by
  intro x
  refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => hy ▸ h0 y⟩
  obtain ⟨y, hy⟩ := (hA' (dZA x)).1 (by rw [← h4, hx, map_zero])
  obtain ⟨z, hz⟩ := (hZA (x - α y)).1 (by rw [map_sub, h3, hy, sub_self])
  obtain ⟨b, hb⟩ := (hB z).1 (by rw [← h2, hz, map_sub, hx, h0, sub_self])
  exact ⟨y + jBA b, by rw [map_add, h1, hb, hz, add_sub_cancel]⟩

/-- Exactness of the sequence of a triple at `h_q(Z, B)`. Primes denote degree `q - 1`. -/
theorem exact_triple_right {jZA : Z →+ ZA} {jZB : Z →+ ZB} {i' : A' →+ B'} {ii' : B' →+ Z'}
    {jBA' : B' →+ BA'} {dZA : ZA →+ A'} {dZB : ZB →+ B'} {β : ZA →+ ZB}
    (hZB : Exact jZB dZB) (hB' : Exact dZB ii') (hA' : Exact dZA (ii'.comp i'))
    (hBA' : Exact i' jBA') (h2 : ∀ z, β (jZA z) = jZB z)
    (h4 : ∀ x, dZB (β x) = i' (dZA x)) : Exact β (jBA'.comp dZB) := by
  intro z
  refine ⟨fun hz => ?_, fun ⟨y, hy⟩ => ?_⟩
  · obtain ⟨a, ha⟩ := (hBA' (dZB z)).1 hz
    obtain ⟨w, hw⟩ := (hA' a).1 (by
      rw [AddMonoidHom.comp_apply, ha]; exact (hB' _).2 ⟨z, rfl⟩)
    obtain ⟨c, hc⟩ := (hZB (z - β w)).1 (by rw [map_sub, h4, hw, ha, sub_self])
    exact ⟨w + jZA c, by rw [map_add, h2, hc, add_sub_cancel]⟩
  · rw [← hy, AddMonoidHom.comp_apply, h4]
    exact (hBA' _).2 ⟨_, rfl⟩

/-- Exactness of the sequence of a triple at `h_q(B, A)`. Here `B`, `Z`, … are the groups in degree
`q`, `ZB'` is `h_{q+1}(Z, B)` and `A'` is `h_{q-1}(A)`. -/
theorem exact_triple_left {ZB' : Type*} [AddCommGroup ZB'] {i : A →+ B} {ii : B →+ Z}
    {jBA : B →+ BA} {jZA : Z →+ ZA} {dBA : BA →+ A'} {dZA : ZA →+ A'} {dZB' : ZB' →+ B}
    {α : BA →+ ZA} (hB : Exact dZB' ii) (hZ : Exact (ii.comp i) jZA) (hBA : Exact jBA dBA)
    (hi : Exact i jBA) (h1 : ∀ b, α (jBA b) = jZA (ii b)) (h3 : ∀ x, dZA (α x) = dBA x) :
    Exact (jBA.comp dZB') α := by
  intro y
  refine ⟨fun hy => ?_, fun ⟨z, hz⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := (hBA y).1 (by rw [← h3, hy, map_zero])
    obtain ⟨a, ha⟩ := (hZ (ii b)).1 (by rw [← h1, hy])
    obtain ⟨z, hz⟩ := (hB (b - i a)).1 (by
      rw [map_sub, ← ha, AddMonoidHom.comp_apply, sub_self])
    refine ⟨z, ?_⟩
    rw [AddMonoidHom.comp_apply, hz, map_sub, (hi (i a)).2 ⟨a, rfl⟩, sub_zero]
  · rw [← hz, AddMonoidHom.comp_apply, h1, (hB _).2 ⟨z, rfl⟩, map_zero]

end Algebra

namespace GHomologyTheory

variable {G : Type u} [Group G] [TopologicalSpace G] (h : GHomologyTheory.{v} G)

/-- `h_q(X, X) = 0`. -/
theorem subsingleton_of_sub_eq_top (P : GTopPair G) (hP : ∀ x, x ∈ P.sub) (q : ℤ) :
    Subsingleton ((h.h q).obj P) := by
  obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
  have key : ∀ q, Bijective (h.map q (GTopPair.fromSub P)) := fun q =>
    h.bijective_map_of_inverse q _
      (GTopPair.ofMap ⟨⟨fun x => ⟨x, hP x⟩, continuous_id.subtype_mk _⟩, fun _ _ => rfl⟩)
      (fun _ => rfl) fun _ => rfl
  have h0 : ∀ z : (h.h (q + 1)).obj P, z = 0 := fun z => by
    have hz : h.d q P z = 0 := (key q).1 <| by
      rw [map_zero]
      exact (h.exact_d_map q P _).2 ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := (h.exact_map_d q P z).1 hz
    obtain ⟨a, rfl⟩ := (key (q + 1)).2 w
    exact (h.exact_map_map (q + 1) P _).2 ⟨a, rfl⟩
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

section Triple

variable {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  (A B : SubMulAction G Z)

/-- The map `(Z, A) → (Z, B)` for `A ⊆ B`. -/
abbrev _root_.TopComb.GTopPair.changeSub {A B : SubMulAction G Z} (hAB : A ≤ B) :
    (⟨Z, A⟩ : GTopPair G) ⟶ ⟨Z, B⟩ where
  toMap := EquivariantMap.id G Z
  mapsTo _ hz := hAB hz

/-- The inclusion `A → B` as a map of spaces. -/
abbrev _root_.TopComb.GTopPair.subIncl {A B : SubMulAction G Z} (hAB : A ≤ B) :
    (GTopPair.ofSpace A : GTopPair G) ⟶ GTopPair.ofSpace B :=
  GTopPair.ofMap ⟨⟨fun x => ⟨x.1, hAB x.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ _ => rfl⟩

/-- The canonical homeomorphism from `A`, as a subspace of `B`, to `A`. -/
abbrev _root_.TopComb.GTopPair.withinSubMap (A B : SubMulAction G Z) :
    (GTopPair.ofSpace (GTopPair.within B A).sub : GTopPair G) ⟶ GTopPair.ofSpace A :=
  GTopPair.ofMap ⟨⟨fun x => ⟨x.1.1, x.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩, fun _ _ => rfl⟩

/-- The connecting homomorphism `h_{q+1}(Z, B) → h_q(B) → h_q(B, A)` of the triple
`(Z, B, A)`. -/
def tripleδ (q : ℤ) :
    (h.h (q + 1)).obj (⟨Z, B⟩ : GTopPair G) →+ (h.h q).obj (GTopPair.within B A) :=
  (h.map q (GTopPair.toPair (GTopPair.within B A))).comp (h.d q ⟨Z, B⟩)

/-- The connecting homomorphism `h_{q+1}(B, A) → h_q(A)`, for `A ⊆ B` regarded as subspaces of
`Z`. -/
def withinδ (q : ℤ) :
    (h.h (q + 1)).obj (GTopPair.within B A) →+ (h.h q).obj (GTopPair.ofSpace A) :=
  (h.map q (GTopPair.withinSubMap A B)).comp (h.d q (GTopPair.within B A))

variable {A B} (hAB : A ≤ B)

include hAB in
theorem bijective_map_withinSubMap (q : ℤ) : Bijective (h.map q (GTopPair.withinSubMap A B)) :=
  h.bijective_map_of_inverse q _ (GTopPair.ofMap ⟨⟨fun x => ⟨⟨x.1, hAB x.2⟩, x.2⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩, fun _ _ => rfl⟩) (fun _ => rfl)
    fun _ => rfl

theorem map_subIncl_withinSubMap (q : ℤ) (a) :
    h.map q (GTopPair.subIncl hAB) (h.map q (GTopPair.withinSubMap A B) a) =
      h.map q (GTopPair.fromSub (GTopPair.within B A)) a :=
  h.map_map q _ _ a

theorem exact_withinδ (q : ℤ) : Exact (h.withinδ A B q) (h.map q (GTopPair.subIncl hAB)) := by
  have hb := h.bijective_map_withinSubMap hAB q
  intro a
  obtain ⟨a, rfl⟩ := hb.2 a
  rw [map_subIncl_withinSubMap, h.exact_d_map q (GTopPair.within B A) a]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg _ hz⟩, fun ⟨z, hz⟩ => ⟨z, hb.1 hz⟩⟩

theorem exact_map_subIncl (q : ℤ) : Exact (h.map q (GTopPair.subIncl hAB))
    (h.map q (GTopPair.toPair (GTopPair.within B A))) := by
  have hb := h.bijective_map_withinSubMap hAB q
  intro b
  refine (h.exact_map_map q (GTopPair.within B A) b).trans ?_
  exact ⟨fun ⟨a, ha⟩ => ⟨_, (h.map_subIncl_withinSubMap hAB q a).trans ha⟩, fun ⟨a, ha⟩ => by
    obtain ⟨a, rfl⟩ := hb.2 a
    exact ⟨a, (h.map_subIncl_withinSubMap hAB q a).symm.trans ha⟩⟩

include hAB in
theorem exact_toPair_withinδ (q : ℤ) :
    Exact (h.map (q + 1) (GTopPair.toPair (GTopPair.within B A))) (h.withinδ A B q) := by
  have hb := h.bijective_map_withinSubMap hAB q
  intro z
  refine Iff.trans ?_ (h.exact_map_d q (GTopPair.within B A) z)
  rw [withinδ, AddMonoidHom.comp_apply]
  exact ⟨fun hz => hb.1 (by rw [hz, map_zero]), fun hz => by rw [hz, map_zero]⟩

/-- The composite `h_q(A) → h_q(B) → h_q(Z)` is induced by the inclusion. -/
theorem map_fromSub_comp_subIncl (q : ℤ) :
    (h.map q (GTopPair.fromSub ⟨Z, B⟩)).comp (h.map q (GTopPair.subIncl hAB)) =
      h.map q (GTopPair.fromSub ⟨Z, A⟩) :=
  AddMonoidHom.ext fun a => h.map_map q _ _ a

theorem map_changeSub_withinToPair (q : ℤ) (x : (h.h q).obj (GTopPair.within B A)) :
    h.map q (GTopPair.changeSub hAB) (h.map q (GTopPair.withinToPair B A) x) = 0 := by
  have := h.subsingleton_of_sub_eq_top (GTopPair.within B B) (fun x => x.2) q
  have e : h.map q (GTopPair.changeSub hAB) (h.map q (GTopPair.withinToPair B A) x) =
      h.map q (GTopPair.withinToPair B B)
        (h.map q (GTopPair.withinIncl le_rfl fun _ h _ => h) x) := by
    rw [map_map, map_map]
    rfl
  rw [e, Subsingleton.elim (h.map q _ x) 0, map_zero]

theorem map_withinToPair_toPair (q : ℤ) (b : (h.h q).obj (GTopPair.ofSpace B)) :
    h.map q (GTopPair.withinToPair B A) (h.map q (GTopPair.toPair (GTopPair.within B A)) b) =
      h.map q (GTopPair.toPair ⟨Z, A⟩) (h.map q (GTopPair.fromSub ⟨Z, B⟩) b) := by
  rw [h.map_map, h.map_map]
  rfl

include hAB in
/-- Exactness of the sequence of the triple at `h_q(B, A)`. -/
theorem exact_tripleδ_incl (q : ℤ) :
    Exact (h.tripleδ A B q) (h.map q (GTopPair.withinToPair B A)) := by
  obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
  refine exact_triple_left (h.exact_d_map (q + 1) ⟨Z, B⟩) ?_ (h.exact_toPair_withinδ hAB q)
    (h.exact_map_subIncl hAB _) (h.map_withinToPair_toPair _)
    (h.d_map q (GTopPair.withinToPair B A))
  rw [h.map_fromSub_comp_subIncl hAB]
  exact h.exact_map_map (q + 1) ⟨Z, A⟩

/-- Exactness of the sequence of the triple at `h_q(Z, A)`. -/
theorem exact_incl_proj (q : ℤ) :
    Exact (h.map q (GTopPair.withinToPair B A)) (h.map q (GTopPair.changeSub hAB)) := by
  obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
  exact exact_triple_middle (h.exact_map_map (q + 1) ⟨Z, B⟩) (h.exact_map_d q ⟨Z, A⟩)
    (h.exact_withinδ hAB q) (h.map_withinToPair_toPair _) (fun z => h.map_map _ _ _ z)
    (h.d_map q (GTopPair.withinToPair B A)) (h.d_map q (GTopPair.changeSub hAB))
    (h.map_changeSub_withinToPair hAB _)

/-- Exactness of the sequence of the triple at `h_{q+1}(Z, B)`. -/
theorem exact_proj_tripleδ (q : ℤ) :
    Exact (h.map (q + 1) (GTopPair.changeSub hAB)) (h.tripleδ A B q) := by
  refine exact_triple_right (jZA := h.map (q + 1) (GTopPair.toPair ⟨Z, A⟩))
    (h.exact_map_d q ⟨Z, B⟩) (h.exact_d_map q ⟨Z, B⟩) ?_ (h.exact_map_subIncl hAB q)
    (fun z => h.map_map _ _ _ z)
    (h.d_map q (GTopPair.changeSub hAB))
  rw [h.map_fromSub_comp_subIncl hAB]
  exact h.exact_d_map q ⟨Z, A⟩

/-- The connecting homomorphism of a triple is natural for `G`-maps of triples. -/
theorem tripleδ_naturality {Z' : Type u} [TopologicalSpace Z'] [MulAction G Z']
    [ContinuousSMul G Z'] {A' B' : SubMulAction G Z'} (f : EquivariantMap G Z Z')
    (hA : ∀ z ∈ A, f z ∈ A') (hB : ∀ z ∈ B, f z ∈ B') (q : ℤ)
    (x : (h.h (q + 1)).obj (⟨Z, B⟩ : GTopPair G)) :
    h.tripleδ A' B' q (h.map (q + 1) (⟨f, hB⟩ : (⟨Z, B⟩ : GTopPair G) ⟶ ⟨Z', B'⟩) x) =
      h.map q (GTopPair.withinMap f hB fun z _ hz => hA z hz) (h.tripleδ A B q x) := by
  rw [tripleδ, tripleδ, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, d_map]
  exact (h.map_map q (GTopPair.ofMap _) (GTopPair.toPair (GTopPair.within B' A')) _).trans
    (h.map_map q (GTopPair.toPair (GTopPair.within B A)) (GTopPair.withinMap f hB _) _).symm

end Triple

end GHomologyTheory

end TopComb
