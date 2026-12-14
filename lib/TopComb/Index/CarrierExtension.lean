module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
public import TauCeti.Topology.Homotopy.Extension.Ball
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TopComb.BorsukUlam

@[expose] public section

/-!
# Equivariant maps with connected carriers

Let `K` be a finite simplicial complex on `ι` and `C` assign to every face `s` of `K` a set
`C s` of a space `Y`, monotone in `s`, such that `C s` is `(|s| − 2)`-connected: nonempty for a
vertex, and every map `S^n → C s` is null-homotopic when `|s| = n + 2`. Then there is a map
`h : |K| → Y` with `h(p) ∈ C(supp p)` for every point `p`, built over the faces by increasing
dimension: on a face `s` with `|s| = n + 2`, `h` is defined on the boundary sphere and maps it to
`C s`, where it is null-homotopic and therefore extends over the face, a closed ball
(`TauCeti`'s ball model of a closed simplex). The pieces glue over the finite closed cover of
each skeleton by closed faces.

The construction is equivariant (`CarrierExtension.exists_equivariant`): if a vertex involution
`ν` preserves `K` and moves every face, `N : |K| → |K|` is the induced involution, `τ` is an
involution of `Y` with `τ (C s) ⊆ C (ν s)`, then `h` can be chosen with `h ∘ N = τ ∘ h`. One face
of each pair `s`, `ν s` is extended as above and the other is defined through `N` and `τ`.

This is the skeleton-by-skeleton construction of the proof of Lemma 4.9 of arXiv:2509.07247.
-/

noncomputable section

open Set Metric AbstractSimplicialComplex

namespace TopComb.CarrierExtension

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (K : AbstractSimplicialComplex ι)

/-- The closed face of `s`: the points supported in `s`. -/
def closedFace (s : Finset ι) : Set K.Realization := {p | p.1.support ⊆ s}

/-- The `k`-skeleton: the points with at most `k` vertices in their support. -/
def skel (k : ℕ) : Set K.Realization := {p | p.1.support.card ≤ k}

variable {K}

omit [Fintype ι] [DecidableEq ι] in
theorem isClosed_closedFace (s : Finset ι) : IsClosed (closedFace K s) := by
  have h : closedFace K s =
      (fun p : K.Realization => (p.1 : ι → ℝ)) ⁻¹' {x | ∀ i ∉ s, x i = 0} := by
    ext p
    simp only [closedFace, mem_ofPred_eq, mem_preimage]
    constructor
    · intro hp i hi
      by_contra h
      exact hi (hp (Finsupp.mem_support_iff.2 h))
    · intro hp i hi
      by_contra h
      exact Finsupp.mem_support_iff.1 hi (hp i h)
  have h' : {x : ι → ℝ | ∀ i ∉ s, x i = 0} = ⋂ i, ⋂ (_ : i ∉ s), {x | x i = 0} := by
    ext x
    simp
  rw [h, h']
  exact IsClosed.preimage (continuous_realization_coe K) (isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const)

omit [Fintype ι] [DecidableEq ι] in
theorem support_nonempty (p : K.Realization) : p.1.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := Realization.sum_eq_one K p
  rw [Finsupp.sum, h, Finset.sum_empty] at h1
  exact zero_ne_one h1

omit [DecidableEq ι] in
/-- Continuity on the `k`-skeleton can be tested on the closed faces with at most `k` vertices. -/
theorem continuousOn_skel {Y : Type*} [TopologicalSpace Y] {h : K.Realization → Y} {k : ℕ}
    (hh : ∀ t ∈ K, t.card ≤ k → ContinuousOn h (closedFace K t)) : ContinuousOn h (skel K k) := by
  have heq : skel K k = ⋃ t : {t : Finset ι // t ∈ K ∧ t.card ≤ k}, closedFace K t.1 := by
    ext p
    simp only [skel, mem_iUnion]
    constructor
    · intro hp
      exact ⟨⟨_, support_mem K p, hp⟩, Finset.Subset.refl _⟩
    · rintro ⟨t, hpt⟩
      exact (Finset.card_le_card hpt).trans t.2.2
  rw [heq]
  exact (locallyFinite_of_finite _).continuousOn_iUnion (fun t => isClosed_closedFace _)
    fun t => hh t.1 t.2.1 t.2.2

/-! ### The ball model of a closed face -/

omit [Fintype ι] in
/-- A closed face with `n + 1` vertices is homeomorphic to the closed unit ball of `ℝⁿ`; the
boundary sphere corresponds to the points of the proper faces. -/
theorem exists_ballHomeomorph {s : Finset ι} (hs : s ∈ K) {n : ℕ} (hcard : s.card = n + 1) :
    ∃ Φ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ {p : K.Realization // p.1.support ⊆ s},
      ∀ z, ‖z.1‖ = 1 ↔ (Φ z).1.1.support ≠ s := by
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_eq_finset (α := Fin (n + 1)) (s := s)
    (by simpa using hcard.symm)
  have himg : Finset.univ.image (f : Fin (n + 1) → ι) = s := by rw [← hf, Finset.map_eq_image]
  have hfK : Finset.univ.image f ∈ K := himg ▸ hs
  let Φ₀ := (realizationTopHomeomorphClosedBall n).symm.trans
    (realizationTopHomeomorphFace K f hfK)
  let Φ := Φ₀.trans (Homeomorph.setCongr
    (s := {x : K.Realization | x.1.support ⊆ Finset.univ.image f})
    (t := {x : K.Realization | x.1.support ⊆ s}) (by rw [himg]))
  refine ⟨Φ, fun z => ?_⟩
  have hval : (Φ z).1.1 = Finsupp.mapDomain f ((realizationTopHomeomorphClosedBall n).symm z).1 :=
    realizationTopHomeomorphFace_val K f hfK _
  rw [hval, Finsupp.mapDomain_support_of_injective f.injective, ← himg, ne_eq,
    Finset.image_inj f.injective, ← ne_eq,
    ← realizationTopHomeomorphClosedBall_norm_eq_one_iff, Homeomorph.apply_symm_apply]

/-! ### Extension over one face -/

variable {Y : Type*} [TopologicalSpace Y]

omit [Fintype ι] in
/-- **Extension over a face.** Let `s` be a face with `n + 2` vertices, and let `h` be continuous
on the boundary of `s` and map it to a set `Z` in which every map `Sⁿ → Z` is null-homotopic.
Then `h` extends from the boundary to a map on the closed face with values in `Z`. -/
theorem exists_extension_face {s : Finset ι} (hs : s ∈ K) {n : ℕ} (hcard : s.card = n + 2)
    {Z : Set Y} (hZ : ∀ g : C(Examples.Sphere n, Z), g.Nullhomotopic) {h : K.Realization → Y}
    (hcont : ContinuousOn h {p | p.1.support ⊂ s}) (hmaps : ∀ p, p.1.support ⊂ s → h p ∈ Z) :
    ∃ G : K.Realization → Y, ContinuousOn G (closedFace K s) ∧
      (∀ p ∈ closedFace K s, G p ∈ Z) ∧ ∀ p, p.1.support ⊂ s → G p = h p := by
  obtain ⟨Φ, hΦ⟩ := exists_ballHomeomorph hs (n := n + 1) hcard
  have hsph : ∀ z : Examples.Sphere n,
      (Φ ⟨z.1, sphere_subset_closedBall z.2⟩).1.1.support ⊂ s := fun z => by
    refine Finset.ssubset_iff_subset_ne.2 ⟨(Φ _).2, ?_⟩
    exact (hΦ _).1 (mem_sphere_zero_iff_norm.1 z.2)
  have hc : Continuous fun z : Examples.Sphere n => (Φ ⟨z.1, sphere_subset_closedBall z.2⟩).1 :=
    continuous_subtype_val.comp (Φ.continuous.comp (by fun_prop))
  let g : C(Examples.Sphere n, Z) :=
    ⟨fun z => ⟨h (Φ ⟨z.1, sphere_subset_closedBall z.2⟩).1, hmaps _ (hsph z)⟩,
      (hcont.comp_continuous hc hsph).subtype_mk _⟩
  obtain ⟨Gb, hGb⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall g).1 (hZ g)
  classical
  let G : K.Realization → Y := fun p =>
    if hp : p.1.support ⊆ s then (Gb (Φ.symm ⟨p, hp⟩)).1 else h p
  refine ⟨G, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (closedFace K s).domRestrict G = fun p => (Gb (Φ.symm ⟨p.1, p.2⟩)).1 := by
      funext p
      simp only [domRestrict_apply, G, show p.1.1.support ⊆ s from p.2, ↓reduceDIte]
    rw [this]
    exact continuous_subtype_val.comp (Gb.continuous.comp (Φ.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)))
  · simp only [G, show p.1.support ⊆ s from hp, ↓reduceDIte]
    exact (Gb _).2
  · have hsub : p.1.support ⊆ s := hp.1
    simp only [G, hsub, ↓reduceDIte]
    set z := Φ.symm ⟨p, hsub⟩ with hz
    have hnorm : ‖z.1‖ = 1 := by
      rw [hΦ, hz, Homeomorph.apply_symm_apply]
      exact hp.ne
    have hz' : z = ⟨z.1, sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 hnorm)⟩ := rfl
    rw [hz', hGb ⟨z.1, mem_sphere_zero_iff_norm.2 hnorm⟩]
    change h (Φ ⟨z.1, _⟩).1 = h p
    rw [← hz', hz, Homeomorph.apply_symm_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- **Extension over a vertex.** A vertex `{v}` is a closed face consisting of one point. -/
theorem exists_extension_vertex {s : Finset ι} (hcard : s.card = 1) {Z : Set Y}
    (hZ : Z.Nonempty) (h : K.Realization → Y) :
    ∃ G : K.Realization → Y, ContinuousOn G (closedFace K s) ∧
      (∀ p ∈ closedFace K s, G p ∈ Z) ∧ ∀ p, p.1.support ⊂ s → G p = h p := by
  refine ⟨fun _ => hZ.some, continuousOn_const, fun _ _ => hZ.some_mem, fun p hp => ?_⟩
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hcard
  exact absurd (Finset.ssubset_singleton_iff.1 hp) (support_nonempty p).ne_empty

/-! ### The equivariant construction -/

/-- The data of a free simplicial involution of `K` with its realization `N`. -/
structure Involution (K : AbstractSimplicialComplex ι) where
  /-- The vertex involution. -/
  ν : ι → ι
  ν_ν : ∀ i, ν (ν i) = i
  /-- The induced involution of the realization. -/
  N : C(K.Realization, K.Realization)
  N_N : ∀ p, N (N p) = p
  support_N : ∀ p, (N p).1.support = p.1.support.image ν
  map_face : ∀ s ∈ K, s.image ν ∈ K
  /-- No face is fixed. -/
  free : ∀ s ∈ K, s.image ν ≠ s

namespace Involution

variable (I : Involution K)

omit [Fintype ι] in
theorem image_image (s : Finset ι) : (s.image I.ν).image I.ν = s := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := s)]
  exact Finset.image_congr fun i _ => I.ν_ν i

omit [Fintype ι] in
theorem image_injective : Function.Injective fun s : Finset ι => s.image I.ν := fun s t h => by
  rw [← I.image_image s, ← I.image_image t]
  exact congrArg (fun u => u.image I.ν) h

omit [Fintype ι] in
theorem card_image (s : Finset ι) : (s.image I.ν).card = s.card :=
  Finset.card_image_of_injective _ fun i j h => by rw [← I.ν_ν i, h, I.ν_ν]

omit [Fintype ι] in
theorem mem_closedFace_N {s : Finset ι} {p : K.Realization} (hp : p ∈ closedFace K s) :
    I.N p ∈ closedFace K (s.image I.ν) := by
  change (I.N p).1.support ⊆ _
  rw [I.support_N]
  exact Finset.image_subset_image hp

omit [Fintype ι] in
theorem ssubset_N {s : Finset ι} {p : K.Realization} (hp : p.1.support ⊂ s) :
    (I.N p).1.support ⊂ s.image I.ν := by
  rw [I.support_N]
  refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.image_subset_image hp.1, fun h => hp.ne ?_⟩
  exact I.image_injective h

omit [Fintype ι] in
theorem card_support_N (p : K.Realization) : (I.N p).1.support.card = p.1.support.card := by
  rw [I.support_N, I.card_image]

end Involution

/-- The induction over the skeleta. -/
theorem exists_skel (I : Involution K) {C : Finset ι → Set Y}
    (hmono : ∀ s t, s ⊆ t → C s ⊆ C t)
    (h0 : ∀ s ∈ K, s.card = 1 → (C s).Nonempty)
    (hconn : ∀ s ∈ K, ∀ n, s.card = n + 2 → ∀ g : C(Examples.Sphere n, C s), g.Nullhomotopic)
    (τ : C(Y, Y)) (hτ : ∀ y, τ (τ y) = y) (hτC : ∀ s, ∀ y ∈ C s, τ y ∈ C (s.image I.ν))
    (y₀ : Y) (k : ℕ) :
    ∃ h : K.Realization → Y, ContinuousOn h (skel K k) ∧
      (∀ p ∈ skel K k, h p ∈ C p.1.support) ∧ ∀ p ∈ skel K k, h (I.N p) = τ (h p) := by
  classical
  induction k with
  | zero =>
    refine ⟨fun _ => y₀, continuousOn_const, fun p hp => ?_, fun p hp => ?_⟩ <;>
      exact absurd (Nat.le_zero.1 hp) (support_nonempty p).card_pos.ne'
  | succ k ih =>
  obtain ⟨h, hcont, hC, heq⟩ := ih
  -- the extension over each face with `k + 1` vertices
  have hext : ∀ s ∈ K, s.card = k + 1 → ∃ G : K.Realization → Y,
      ContinuousOn G (closedFace K s) ∧ (∀ p ∈ closedFace K s, G p ∈ C s) ∧
        ∀ p, p.1.support ⊂ s → G p = h p := by
    intro s hs hcard
    have hbd : ∀ p : K.Realization, p.1.support ⊂ s → p ∈ skel K k := fun p hp => by
      have := Finset.card_lt_card hp
      change p.1.support.card ≤ k
      omega
    rcases k with _ | n
    · exact exists_extension_vertex hcard (h0 s hs hcard) h
    · exact exists_extension_face hs hcard (hconn s hs n hcard)
        (hcont.mono fun p hp => hbd p hp)
        fun p hp => hmono _ _ hp.1 (hC p (hbd p hp))
  have : Nonempty Y := ⟨y₀⟩
  choose! G hGc hGC hGh using hext
  -- one face of each pair `s`, `ν s` is extended, the other is defined by symmetry
  let e := Fintype.equivFin (Finset ι)
  let rep : Finset ι → Prop := fun s => e s < e (s.image I.ν)
  have hrep : ∀ s ∈ K, rep s ∨ rep (s.image I.ν) := by
    intro s hs
    rcases lt_or_gt_of_ne (fun h => I.free s hs (e.injective h).symm) with h | h
    · exact Or.inl h
    · right
      change e (s.image I.ν) < e ((s.image I.ν).image I.ν)
      rwa [I.image_image]
  have hrep' : ∀ s, rep s → ¬ rep (s.image I.ν) := by
    intro s h h'
    change e (s.image I.ν) < e ((s.image I.ν).image I.ν) at h'
    rw [I.image_image] at h'
    exact lt_asymm h h'
  let G' : Finset ι → K.Realization → Y := fun s =>
    if rep s then G s else fun p => τ (G (s.image I.ν) (I.N p))
  have hG'face : ∀ s ∈ K, s.card = k + 1 → ContinuousOn (G' s) (closedFace K s) ∧
      (∀ p ∈ closedFace K s, G' s p ∈ C s) ∧ ∀ p, p.1.support ⊂ s → G' s p = h p := by
    intro s hs hcard
    by_cases hr : rep s
    · simp only [G', hr, ↓reduceIte]
      exact ⟨hGc s hs hcard, hGC s hs hcard, hGh s hs hcard⟩
    · simp only [G', hr, ↓reduceIte]
      have hs' : s.image I.ν ∈ K := I.map_face s hs
      have hcard' : (s.image I.ν).card = k + 1 := by rw [I.card_image, hcard]
      refine ⟨τ.continuous.comp_continuousOn ((hGc _ hs' hcard').comp I.N.continuous.continuousOn
        fun p hp => I.mem_closedFace_N hp), fun p hp => ?_, fun p hp => ?_⟩
      · have := hτC _ _ (hGC _ hs' hcard' _ (I.mem_closedFace_N hp))
        rwa [I.image_image] at this
      · have hpk : p ∈ skel K k := by
          have := Finset.card_lt_card hp
          change p.1.support.card ≤ k
          omega
        rw [hGh _ hs' hcard' _ (I.ssubset_N hp), heq p hpk, hτ]
  let h' : K.Realization → Y := fun p =>
    if p.1.support.card = k + 1 then G' p.1.support p else h p
  have hlow : ∀ p : K.Realization, p.1.support.card ≤ k → h' p = h p := fun p hp => by
    simp only [h', show p.1.support.card ≠ k + 1 by omega, ↓reduceIte]
  have htop : ∀ p : K.Realization, p.1.support.card = k + 1 → h' p = G' p.1.support p :=
    fun p hp => by simp only [h', hp, ↓reduceIte]
  refine ⟨h', continuousOn_skel fun t ht htk => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rcases (Nat.lt_or_ge t.card (k + 1)) with hlt | hge
    · refine (hcont.mono fun p hp => ?_).congr fun p hp => hlow p ?_
      · exact (Finset.card_le_card hp).trans (Nat.le_of_lt_succ hlt)
      · exact (Finset.card_le_card hp).trans (Nat.le_of_lt_succ hlt)
    · have htc : t.card = k + 1 := le_antisymm htk hge
      refine (hG'face t ht htc).1.congr fun p hp => ?_
      by_cases hpt : p.1.support = t
      · rw [htop p (hpt ▸ htc), hpt]
      · have hss : p.1.support ⊂ t := Finset.ssubset_iff_subset_ne.2 ⟨hp, hpt⟩
        have := Finset.card_lt_card hss
        rw [hlow p (by omega), (hG'face t ht htc).2.2 p hss]
  · change p.1.support.card ≤ k + 1 at hp
    rcases Nat.lt_or_ge p.1.support.card (k + 1) with hlt | hge
    · rw [hlow p (by omega)]
      exact hC p (show p.1.support.card ≤ k by omega)
    · have hpc : p.1.support.card = k + 1 := le_antisymm hp hge
      rw [htop p hpc]
      exact (hG'face _ (support_mem K p) hpc).2.1 p (Finset.Subset.refl _)
  · change p.1.support.card ≤ k + 1 at hp
    rcases Nat.lt_or_ge p.1.support.card (k + 1) with hlt | hge
    · rw [hlow p (by omega), hlow _ (by rw [I.card_support_N]; omega)]
      exact heq p (show p.1.support.card ≤ k by omega)
    · have hpc : p.1.support.card = k + 1 := le_antisymm hp hge
      rw [htop p hpc, htop _ (by rw [I.card_support_N]; exact hpc), I.support_N]
      set s := p.1.support with hs
      by_cases hr : rep s
      · have hr' := hrep' s hr
        simp only [G', hr, hr', ↓reduceIte, I.image_image, I.N_N]
      · have hr' : rep (s.image I.ν) := (hrep s (support_mem K p)).resolve_left hr
        simp only [G', hr, hr', ↓reduceIte, hτ]

/-- **Equivariant maps with connected carriers.** Let `K` be a finite simplicial complex with a
free simplicial involution `I` (vertex involution `ν`, realization `N`), and let `C` assign to
every finite set of vertices a set of `Y`, monotone, with `C s` nonempty for a vertex `s` and every
map `Sⁿ → C s` null-homotopic when `s` is a face with `n + 2` vertices. Let `τ` be an involution of
`Y` with `τ (C s) ⊆ C (ν s)`. Then there is a map `h : |K| → Y` with `h p ∈ C (supp p)` and
`h (N p) = τ (h p)` for every point `p`. -/
theorem exists_equivariant (I : Involution K) {C : Finset ι → Set Y}
    (hmono : ∀ s t, s ⊆ t → C s ⊆ C t)
    (h0 : ∀ s ∈ K, s.card = 1 → (C s).Nonempty)
    (hconn : ∀ s ∈ K, ∀ n, s.card = n + 2 → ∀ g : C(Examples.Sphere n, C s), g.Nullhomotopic)
    (τ : C(Y, Y)) (hτ : ∀ y, τ (τ y) = y) (hτC : ∀ s, ∀ y ∈ C s, τ y ∈ C (s.image I.ν)) :
    ∃ h : C(K.Realization, Y), (∀ p, h p ∈ C p.1.support) ∧ ∀ p, h (I.N p) = τ (h p) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨v⟩⟩
  · have : IsEmpty K.Realization := ⟨fun p => by
      obtain ⟨i, -⟩ := support_nonempty p
      exact hι.elim i⟩
    exact ⟨⟨fun p => isEmptyElim p, continuous_of_discreteTopology⟩, fun p => isEmptyElim p,
      fun p => isEmptyElim p⟩
  obtain ⟨y₀, -⟩ := h0 {v} (K.singleton_mem v) (Finset.card_singleton v)
  obtain ⟨h, hcont, hC, heq⟩ :=
    exists_skel I hmono h0 hconn τ hτ hτC y₀ (Fintype.card ι)
  have huniv : skel K (Fintype.card ι) = univ :=
    eq_univ_of_forall fun p => Finset.card_le_univ _
  rw [huniv] at hcont
  exact ⟨⟨h, continuousOn_univ.1 hcont⟩, fun p => hC p (huniv ▸ mem_univ p),
    fun p => heq p (huniv ▸ mem_univ p)⟩

end TopComb.CarrierExtension
