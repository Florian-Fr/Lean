module

public import TopComb.FiniteSpaces.FreeFaces
public import TopComb.GraphConfiguration.OrbitSpace
public import TopComb.Morse.Matching
public import TopComb.Smith.Realization
public import TopComb.SubgroupComplexes.EquivariantFiberLemma

/-!
# Orbit spaces of simplicial complexes and matchings of orbits of faces

Let a finite group `G` act on a simplicial complex `K` such that a vertex `v` and a translate `g v`
in one face are equal. Then the orbits of the faces form a partially ordered set, and the orbit
space `|K| / G` is homotopy equivalent to its order complex. If `K` is finite, the orbits of the
faces are the cells of `|K| / G`, and discrete Morse theory applies.

* `TopComb.SubgroupComplexes.nonempty_homotopyEquiv_orbitSpace_faceOrbits`: the orbit space and the
  order complex of the poset of orbits of faces.
* `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_of_partner`: **a criterion for
  contractibility of the orbit space.** The faces outside one orbit of vertices are matched in pairs
  `σ`, `σ ∪ {v}`, equivariantly and up to the action of the stabilizer of `σ`, and a function on the
  faces excludes cycles.

## References

* R. Forman, *Morse theory for cell complexes*, Adv. Math. 134 (1998), 90–145.
* G. E. Bredon, *Introduction to Compact Transformation Groups*, 1972, Chapter III.
-/

@[expose] public section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike MulAction
open scoped ContinuousMap

namespace TopComb.SubgroupComplexes

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant faceMulActionPre covariantClass_face

variable {V : Type*} {G : Type*} [Group G] [Finite G] [MulAction G V]

/-! ### The poset of the orbits of the faces -/

section Orbits

variable (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G]

variable (G) in
/-- The orbits of the faces of `K` under the action of `G`. -/
abbrev FaceOrbits : Type _ := orbitRel.Quotient G (Face K.toPreAbstractSimplicialComplex)

/-- The order on the orbits of faces: an orbit is below another one if a face of the first one is
contained in a face of the second one. -/
noncomputable instance faceOrbitsPartialOrder : PartialOrder (FaceOrbits G K) :=
  StratifyingPoset.orbitPartialOrder fun g _ _ h => smul_le_smul_of_covariant g h

variable {K}

variable (G) in
/-- The orbit of a face. -/
noncomputable def faceOrbit (σ : Face K.toPreAbstractSimplicialComplex) : FaceOrbits G K :=
  Quotient.mk _ σ

omit [Finite G] in
theorem faceOrbit_smul (g : G) (σ : Face K.toPreAbstractSimplicialComplex) :
    faceOrbit G (g • σ) = faceOrbit G σ := Quotient.sound ⟨g, rfl⟩

omit [Finite G] in
theorem faceOrbit_eq_iff {σ τ : Face K.toPreAbstractSimplicialComplex} :
    faceOrbit G σ = faceOrbit G τ ↔ ∃ g : G, g • τ = σ := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    exact faceOrbit_smul g τ

theorem faceOrbit_le_iff {σ τ : Face K.toPreAbstractSimplicialComplex} :
    faceOrbit G σ ≤ faceOrbit G τ ↔ ∃ g : G, σ ≤ g • τ :=
  StratifyingPoset.mk_le_mk_iff fun g _ _ h => smul_le_smul_of_covariant g h

theorem faceOrbit_mono {σ τ : Face K.toPreAbstractSimplicialComplex} (h : σ ≤ τ) :
    faceOrbit G σ ≤ faceOrbit G τ := faceOrbit_le_iff.2 ⟨1, by rwa [one_smul]⟩

/-- An orbit below the orbit of `τ` contains a face of `τ`. -/
theorem exists_faceOrbit_eq_of_le {a : FaceOrbits G K} {τ : Face K.toPreAbstractSimplicialComplex}
    (h : a ≤ faceOrbit G τ) : ∃ σ ≤ τ, faceOrbit G σ = a := by
  induction a using Quotient.inductionOn with
  | h σ =>
    obtain ⟨g, hg⟩ := faceOrbit_le_iff.1 h
    refine ⟨g⁻¹ • σ, ?_, faceOrbit_smul _ _⟩
    simpa using smul_le_smul_of_covariant g⁻¹ hg

variable (hK : Smith.ConditionA' K G)
include hK

/-- Different faces of one face lie in different orbits, and the inclusions of the faces of one face
are determined by the orbits. -/
theorem faceOrbit_le_iff_of_le {σ σ' τ : Face K.toPreAbstractSimplicialComplex} (hσ : σ ≤ τ)
    (hσ' : σ' ≤ τ) : faceOrbit G σ ≤ faceOrbit G σ' ↔ σ ≤ σ' := by
  refine ⟨fun h => ?_, faceOrbit_mono⟩
  obtain ⟨g, hg⟩ := faceOrbit_le_iff.1 h
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 (hg hv)
  have h := hK g τ.2 w (hσ' hw) (hσ hv)
  exact Set.mem_of_eq_of_mem h hw

/-- **The orbit space and the orbits of faces.** If a finite group acts on a simplicial complex such
that a vertex and a different translate are never in one face, the orbit space of the realization is
homotopy equivalent to the order complex of the poset of the orbits of faces. (It is the barycentric
subdivision of the orbit space, which is a regular cell complex.) -/
theorem nonempty_homotopyEquiv_orbitSpace_faceOrbits :
    Nonempty (orbitRel.Quotient G K.Realization ≃ₕ
      (orderComplex (FaceOrbits G K)).Realization) := by
  classical
  let F := Face K.toPreAbstractSimplicialComplex
  have hreg : Smith.IsRegularAction (orderComplex F) G :=
    Smith.isRegularAction_barycentricSubdivision (Smith.conditionA_iff_conditionA'.2 hK)
  have hq : (orderComplex F).quotient G = orderComplex (FaceOrbits G K) := by
    refine SetLike.ext fun s => ?_
    rw [mem_quotient_iff_image]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      obtain ⟨hne, hch⟩ := mem_orderComplex_iff.1 hρ
      refine mem_orderComplex_iff.2 ⟨hne.image _, ?_⟩
      rw [Finset.coe_image]
      rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩ -
      exact (hch.total hσ hτ).imp faceOrbit_mono faceOrbit_mono
    · intro hs
      obtain ⟨hne, hch⟩ := mem_orderComplex_iff.1 hs
      obtain ⟨m, hm, hmax⟩ := hch.exists_isGreatest s.finite_toSet hne
      obtain ⟨μ, rfl⟩ : ∃ μ : F, faceOrbit G μ = m := Quotient.exists_rep m
      have : Nonempty F := ⟨μ⟩
      choose! f hf hf' using fun a (ha : a ∈ s) => exists_faceOrbit_eq_of_le (hmax ha)
      refine ⟨s.image f, mem_orderComplex_iff.2 ⟨Finset.image_nonempty.2 hne, ?_⟩, ?_⟩
      · rw [Finset.coe_image]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ -
        refine (hch.total ha hb).imp (fun h => ?_) fun h => ?_ <;>
        · beta_reduce
          rw [← faceOrbit_le_iff_of_le hK (hf _ (by assumption)) (hf _ (by assumption)),
            hf' _ (by assumption), hf' _ (by assumption)]
          exact h
      · rw [Finset.image_image]
        ext a
        rw [Finset.mem_image]
        exact ⟨fun ⟨b, hb, h⟩ => (h.symm.trans (hf' b hb)) ▸ hb, fun ha => ⟨a, ha, hf' a ha⟩⟩
  have e := Smith.realizationQuotientHomeomorph (orderComplex F) G
  rw [hq] at e
  exact ⟨(equivariantHomotopyEquivFace K).orbitHomotopyEquiv.trans e.toHomotopyEquiv⟩

end Orbits

/-! ### Matchings -/

section Matching

variable (G) in
/-- The translate of a finite set of vertices. -/
noncomputable abbrev translate (g : G) (σ : Finset V) : Finset V :=
  σ.map ⟨(g • ·), MulAction.injective g⟩

variable {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G]

omit [Finite G] in
theorem card_eq_of_faceOrbit_eq {σ τ : Face K.toPreAbstractSimplicialComplex}
    (h : faceOrbit G σ = faceOrbit G τ) : σ.1.card = τ.1.card := by
  obtain ⟨g, rfl⟩ := faceOrbit_eq_iff.1 h
  exact Finset.card_map _

variable [Finite V] [DecidableEq V]

/-- **Contractible orbit spaces.** Let a finite group `G` act on a finite simplicial complex `K`
such that a vertex and a different translate are never in one face. Let `R σ v` be a `G`-invariant
relation between faces `σ` and vertices `v ∉ σ` for which `σ ∪ {v}` is a face, with the following
properties.

* The vertices `v` with `R σ v` are permuted transitively by the stabilizer of `σ`.
* If `R σ v`, there is no `w` with `R (σ ∪ {v}) w`, and `σ` is determined by `σ ∪ {v}`.
* All faces are of the form `σ` or `σ ∪ {v}` with `R σ v`, except for the translates of one vertex
  `x`, and there is no `v` with `R {x} v`.
* There is an invariant function `f` such that `f σ < f τ` if `R σ v`, `R τ w`, and `τ ≠ σ` is a
  facet of `σ ∪ {v}`.

Then the orbit space of the realization of `K` is contractible. In fact the pairs form an acyclic
matching on the cells of the orbit space, with one critical cell, the orbit of `x`. -/
theorem contractibleSpace_orbitSpace_of_partner (hK : Smith.ConditionA' K G)
    (R : Finset V → V → Prop)
    (hmem : ∀ σ ∈ K, ∀ v, R σ v → v ∉ σ ∧ insert v σ ∈ K)
    (hsmul : ∀ (g : G), ∀ σ ∈ K, ∀ v, R σ v → R (translate G g σ) (g • v))
    (hconj : ∀ σ ∈ K, ∀ v w, R σ v → R σ w → ∃ g : G, translate G g σ = σ ∧ g • v = w)
    (hup : ∀ σ ∈ K, ∀ v w, R σ v → ¬ R (insert v σ) w)
    (hinj : ∀ σ ∈ K, ∀ τ ∈ K, ∀ v w, R σ v → R τ w → insert v σ = insert w τ → σ = τ)
    (x : V) (hx : ∀ v, ¬ R {x} v)
    (hcrit : ∀ σ ∈ K, (∃ v, R σ v) ∨ (∃ τ ∈ K, ∃ v, R τ v ∧ σ = insert v τ) ∨ ∃ g : G, σ = {g • x})
    (f : Finset V → ℕ) (hf : ∀ (g : G), ∀ σ ∈ K, f (translate G g σ) = f σ)
    (hfR : ∀ σ ∈ K, ∀ τ ∈ K, ∀ v w, R σ v → R τ w → τ ⊆ insert v σ → τ.card = σ.card → τ ≠ σ →
      f σ < f τ) :
    ContractibleSpace (orbitRel.Quotient G K.Realization) := by
  classical
  let F := Face K.toPreAbstractSimplicialComplex
  let Q := FaceOrbits G K
  have : Finite F := inferInstance
  have : Finite Q := Quotient.finite _
  let c : Q → ℕ := Quotient.lift (fun σ : F => σ.1.card) fun σ τ h =>
    card_eq_of_faceOrbit_eq (G := G) (Quotient.sound h)
  let t : Q → ℕ := Quotient.lift (fun σ : F => f σ.1) fun σ τ h => by
    obtain ⟨g, rfl⟩ := faceOrbit_eq_iff.1 (Quotient.sound h)
    exact hf g _ τ.2
  have hc (σ : F) : c (faceOrbit G σ) = σ.1.card := rfl
  have hcmono : StrictMono c := by
    intro a b hab
    obtain ⟨τ, rfl⟩ : ∃ τ : F, faceOrbit G τ = b := Quotient.exists_rep b
    obtain ⟨σ, hσ, rfl⟩ := exists_faceOrbit_eq_of_le hab.le
    exact Finset.card_lt_card (lt_of_le_of_ne hσ fun h => hab.ne (congrArg _ (Subtype.ext h)))
  let E (σ : F) (v : V) (h : R σ.1 v) : F := ⟨insert v σ.1, (hmem _ σ.2 v h).2⟩
  have hEc (σ : F) (v : V) (h : R σ.1 v) : (E σ v h).1.card = σ.1.card + 1 :=
    Finset.card_insert_of_notMem (hmem _ σ.2 v h).1
  have hEg (g : G) (σ : F) (v : V) (h : R σ.1 v) :
      g • E σ v h = E (g • σ) (g • v) (hsmul g _ σ.2 v h) :=
    Subtype.ext (Finset.map_insert _ _ _)
  let S : Set (Q × Q) := {p | ∃ (σ : F) (v : V) (h : R σ.1 v),
    p = (faceOrbit G σ, faceOrbit G (E σ v h))}
  have hle (σ : F) (v : V) (h : R σ.1 v) : σ ≤ E σ v h := Finset.subset_insert _ _
  have hcov : ∀ p ∈ S, p.1 ⋖ p.2 := by
    rintro _ ⟨σ, v, h, rfl⟩
    refine ⟨lt_of_le_of_ne (faceOrbit_mono (hle σ v h)) fun h' => ?_, fun a h₁ h₂ => ?_⟩
    · have := card_eq_of_faceOrbit_eq h'
      rw [hEc _ _ h] at this
      omega
    · have h₁ := hcmono h₁
      have h₂ := hcmono h₂
      rw [hc] at h₁
      rw [hc, hEc _ _ h] at h₂
      omega
  have hdisj (σ τ : F) (v w : V) (h : R σ.1 v) (h' : R τ.1 w) :
      faceOrbit G σ ≠ faceOrbit G (E τ w h') := by
    intro e
    obtain ⟨g, rfl⟩ := faceOrbit_eq_iff.1 e
    have h₁ : R (g⁻¹ • g • E τ w h').1 (g⁻¹ • v) := hsmul g⁻¹ _ (g • E τ w h').2 v h
    rw [inv_smul_smul] at h₁
    exact hup _ τ.2 w (g⁻¹ • v) h' h₁
  have hS₁ (σ τ : F) (v w : V) (h : R σ.1 v) (h' : R τ.1 w) (e : faceOrbit G σ = faceOrbit G τ) :
      faceOrbit G (E σ v h) = faceOrbit G (E τ w h') := by
    obtain ⟨g, rfl⟩ := faceOrbit_eq_iff.1 e
    obtain ⟨k, hk, hk'⟩ := hconj _ (g • τ).2 (g • w) v (hsmul g _ τ.2 w h') h
    refine faceOrbit_eq_iff.2 ⟨k * g, ?_⟩
    rw [mul_smul, hEg _ _ _ h', hEg _ _ _ (hsmul g _ τ.2 w h')]
    refine Subtype.ext ?_
    change insert (k • g • w) (translate G k (g • τ).1) = insert v (g • τ).1
    rw [hk, hk']
  have hS₂ (σ τ : F) (v w : V) (h : R σ.1 v) (h' : R τ.1 w)
      (e : faceOrbit G (E σ v h) = faceOrbit G (E τ w h')) : faceOrbit G σ = faceOrbit G τ := by
    obtain ⟨g, hg⟩ := faceOrbit_eq_iff.1 e
    rw [hEg _ _ _ h'] at hg
    have := hinj _ (g • τ).2 _ σ.2 _ v (hsmul g _ τ.2 w h') h (congrArg Subtype.val hg)
    exact faceOrbit_eq_iff.2 ⟨g, Subtype.ext this⟩
  have huniq : ∀ p ∈ S, ∀ q ∈ S, ∀ x, (x = p.1 ∨ x = p.2) → (x = q.1 ∨ x = q.2) → p = q := by
    rintro _ ⟨σ, v, h, rfl⟩ _ ⟨τ, w, h', rfl⟩ x (rfl | rfl) (e | e)
    · exact Prod.ext e (hS₁ _ _ _ _ h h' e)
    · exact (hdisj _ _ _ _ h h' e).elim
    · exact (hdisj _ _ _ _ h' h e.symm).elim
    · have e' := hS₂ _ _ _ _ h h' e
      exact Prod.ext e' e
  let M := PosetMatching.ofPairs S hcov huniq
  have hM (a b : Q) : a ∈ M.lower ∧ M.up a = b ↔ (a, b) ∈ S := by
    rw [← PosetMatching.mk_mem_pairs, PosetMatching.pairs_ofPairs]
  have hlow {a : Q} (ha : a ∈ M.lower) : ∃ (σ : F) (v : V) (h : R σ.1 v),
      a = faceOrbit G σ ∧ M.up a = faceOrbit G (E σ v h) := by
    obtain ⟨σ, v, h, e⟩ := (hM a _).1 ⟨ha, rfl⟩
    exact ⟨σ, v, h, (Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2⟩
  have hlow' (σ : F) (v : V) (h : R σ.1 v) : faceOrbit G σ ∈ M.lower ∧
      M.up (faceOrbit G σ) = faceOrbit G (E σ v h) := (hM _ _).2 ⟨σ, v, h, rfl⟩
  -- the matching is acyclic
  have hacyc : M.IsAcyclic := by
    refine PosetMatching.isAcyclic_of_strictMono_step
      (Q := ℕ ×ₗ ℕᵒᵈ) (fun a => toLex (c a, OrderDual.toDual (t a))) fun a b hab => ?_
    obtain ⟨ha, hb, hne, hlt⟩ := hab
    obtain ⟨σ, v, h, rfl, hup'⟩ := hlow hb
    rw [hup'] at hlt
    obtain ⟨τ, hτ, rfl⟩ := exists_faceOrbit_eq_of_le hlt.le
    obtain ⟨τ', w, h', e, -⟩ := hlow ha
    obtain ⟨g, rfl⟩ := faceOrbit_eq_iff.1 e
    have h' := hsmul g _ τ'.2 w h'
    have hcard := hcmono hlt
    rw [hc, hc, hEc _ _ h] at hcard
    refine Prod.Lex.toLex_lt_toLex.2 ?_
    rcases Nat.lt_or_ge (g • τ').1.card σ.1.card with h₁ | h₁
    · exact Or.inl h₁
    · have h₂ : (g • τ').1.card = σ.1.card := by omega
      refine Or.inr ⟨h₂, OrderDual.toDual_lt_toDual.2 ?_⟩
      exact hfR _ σ.2 _ (g • τ').2 v _ h h' hτ h₂ fun e => hne (congrArg _ (Subtype.ext e))
  -- the critical element
  let X : F := ⟨{x}, K.singleton_mem x⟩
  let o : Q := faceOrbit G X
  have homin : ∀ a : Q, a ≤ o → a = o := by
    intro a ha
    obtain ⟨σ, hσ, rfl⟩ := exists_faceOrbit_eq_of_le ha
    refine congrArg _ (Subtype.ext ?_)
    exact (Finset.subset_singleton_iff.1 (hσ : σ.1 ⊆ {x})).resolve_left
      (K.isRelLowerSet_faces σ.2).1.ne_empty
  have ho : o ∉ M.lower := by
    intro h
    obtain ⟨σ, v, h, e, -⟩ := hlow h
    obtain ⟨g, hg⟩ := faceOrbit_eq_iff.1 e
    have h₁ : R (g • σ).1 (g • v) := hsmul g _ σ.2 v h
    rw [hg] at h₁
    exact hx _ h₁
  have hinv {T : Set Q} (hT : M.IsInvariant T) {a : Q} (ha : a ∈ M.lower) : M.up a ∈ T ↔ a ∈ T :=
    hT a ha
  have hLinv : M.IsInvariant {o} := by
    intro a ha
    refine iff_of_false (fun h => ?_) fun h => ho (h ▸ ha)
    have := PosetMatching.lt_up ha
    rw [h] at this
    exact this.ne (homin a this.le)
  have hLlow : IsLowerSet ({o} : Set Q) := fun a b hab ha => homin b (hab.trans (ha : a = o).le)
  have hcritical : M.critical ⊆ {o} := by
    rintro a ⟨ha, ha'⟩
    obtain ⟨σ, rfl⟩ : ∃ σ : F, faceOrbit G σ = a := Quotient.exists_rep a
    rcases hcrit _ σ.2 with ⟨v, h⟩ | ⟨τ, hτ, v, h, e⟩ | ⟨g, e⟩
    · exact (ha (hlow' σ v h).1).elim
    · have h' := hlow' ⟨τ, hτ⟩ v h
      exact (ha' ⟨_, h'.1, h'.2.trans (congrArg _ (Subtype.ext e.symm))⟩).elim
    · exact faceOrbit_eq_iff.2 ⟨g, Subtype.ext ((Finset.map_singleton _ _).trans e.symm)⟩
  -- the elementary collapses
  have key : ∀ n, ∀ T : Set Q, T.ncard = n → M.IsInvariant T → IsLowerSet T → o ∈ T →
      FiniteSpaces.WeakCollapsesTo T {o} := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hn hT hTlow hoT
      by_cases hne : (T \ {o}).Nonempty
      swap
      · have : T = {o} := Set.Subset.antisymm
          (Set.sdiff_eq_empty.1 (Set.not_nonempty_iff_eq_empty.1 hne))
          (Set.singleton_subset_iff.2 hoT)
        rw [this]
      obtain ⟨a, ha, haT, hbT, hfree⟩ := hacyc.exists_freePair hT hLinv hLlow
        (Set.inter_subset_right.trans hcritical) (Set.toFinite _) hne
      obtain ⟨σ, v, h, rfl, hb⟩ := hlow ha
      set b := M.up (faceOrbit G σ) with hbdef
      have hab : faceOrbit G σ < b := PosetMatching.lt_up ha
      set T' := T \ {faceOrbit G σ} with hT'
      -- the first step
      have h₁ : FiniteSpaces.IsWeakPoint T (faceOrbit G σ) := by
        refine .inr ⟨haT.1, FiniteSpaces.isDismantlable_of_comparable (Set.toFinite _) (c := b)
          ⟨hbT.1, hab⟩ fun y hy => .inl ?_⟩
        exact ((hfree y hy.1 hy.2.le).resolve_left hy.2.ne').le
      -- the second step
      have h₂ : FiniteSpaces.IsWeakPoint T' b := by
        refine .inl ⟨⟨hbT.1, fun h => hab.ne' h⟩, ?_⟩
        let e : {τ : F // τ ≤ E σ v h} ↪o Q := OrderEmbedding.ofMapLEIff
          (fun τ => faceOrbit G τ.1) fun τ τ' => faceOrbit_le_iff_of_le hK τ.2 τ'.2
        have himage : {y | y ∈ T' ∧ y < b} =
            e '' {τ | τ.1 ≠ E σ v h ∧ τ.1 ≠ σ} := by
          ext y
          constructor
          · rintro ⟨hy, hyb⟩
            rw [hb] at hyb
            obtain ⟨τ, hτ, rfl⟩ := exists_faceOrbit_eq_of_le hyb.le
            exact ⟨⟨τ, hτ⟩, ⟨fun h => hyb.ne (congrArg _ h), fun h => hy.2 (congrArg _ h)⟩, rfl⟩
          · rintro ⟨⟨τ, hτ⟩, ⟨h₁, h₂⟩, rfl⟩
            have hlt : e ⟨τ, hτ⟩ < b := by
              rw [hb]
              exact (e.lt_iff_lt (a := ⟨τ, hτ⟩) (b := ⟨E σ v h, le_rfl⟩)).2
                (lt_of_le_of_ne hτ fun h => h₁ (congrArg Subtype.val h))
            refine ⟨⟨hTlow hlt.le hbT.1, fun h' => h₂ ?_⟩, hlt⟩
            exact congrArg Subtype.val (e.injective (a₁ := ⟨τ, hτ⟩) (a₂ := ⟨σ, hle σ v h⟩) h')
        rw [himage, FiniteSpaces.isDismantlable_image]
        have hvE : v ∈ (E σ v h).1 := Finset.mem_insert_self _ _
        have hins (τ : {τ : F // τ ≤ E σ v h}) : insert v τ.1.1 ⊆ (E σ v h).1 :=
          Finset.insert_subset hvE τ.2
        let ψ (τ : {τ : F // τ ≤ E σ v h}) : {τ : F // τ ≤ E σ v h} :=
          ⟨⟨insert v τ.1.1, K.isRelLowerSet_faces.mem_of_le (E σ v h).2 (hins τ)
            (Finset.insert_nonempty _ _)⟩, hins τ⟩
        have hvσ := (hmem _ σ.2 v h).1
        have hσne : σ.1.Nonempty := (K.isRelLowerSet_faces σ.2).1
        refine FiniteSpaces.isDismantlable_of_increasing (Set.toFinite _) (ψ := ψ)
          (c := ⟨⟨{v}, K.singleton_mem v⟩, Finset.singleton_subset_iff.2 hvE⟩)
          (fun τ _ τ' _ h => Finset.insert_subset_insert _ h)
          (fun τ hτ => ⟨fun h' => ?_, fun h' => ?_⟩)
          (fun τ _ => Finset.subset_insert _ _) ⟨fun h' => ?_, fun h' => ?_⟩
          fun τ _ => Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
        · have h' : insert v τ.1.1 = insert v σ.1 := congrArg Subtype.val h'
          by_cases hv : v ∈ τ.1.1
          · rw [Finset.insert_eq_of_mem hv] at h'
            exact hτ.1 (Subtype.ext h')
          · refine hτ.2 (Subtype.ext ?_)
            rw [← Finset.erase_insert hv, h', Finset.erase_insert hvσ]
        · exact hvσ (congrArg Subtype.val h' ▸ Finset.mem_insert_self _ _)
        · have h' : {v} = insert v σ.1 := congrArg Subtype.val h'
          obtain ⟨w, hw⟩ := hσne
          have := h' ▸ Finset.mem_insert_of_mem (b := v) hw
          exact hvσ (Finset.mem_singleton.1 this ▸ hw)
        · exact hvσ (congrArg Subtype.val h' ▸ Finset.mem_singleton_self _)
      have h₃ : FiniteSpaces.WeakCollapsesTo (T' \ {b}) {o} := by
        have hsub : T' \ {b} ⊂ T := ⟨Set.sdiff_subset.trans Set.sdiff_subset, fun h =>
          (h haT.1).1.2 rfl⟩
        refine ih _ (hn ▸ Set.ncard_lt_ncard hsub (Set.toFinite _)) _ rfl ?_ ?_ ?_
        · intro a' ha'
          have hne₁ : M.up a' ≠ faceOrbit G σ := fun h => M.up_notMem ha' (h ▸ ha)
          have hne₂ : a' ≠ b := fun h => M.up_notMem ha (hbdef ▸ h ▸ ha')
          have hiff : M.up a' = b ↔ a' = faceOrbit G σ :=
            ⟨fun h => M.injOn_up ha' ha h, fun h => h ▸ rfl⟩
          refine ⟨fun h => ⟨⟨(hT _ ha').1 h.1.1, fun h' => h.2 (hiff.2 h')⟩, hne₂⟩,
            fun h => ⟨⟨(hT _ ha').2 h.1.1, hne₁⟩, fun h' => h.1.2 (hiff.1 h')⟩⟩
        · intro y z hzy hy
          refine ⟨⟨hTlow hzy hy.1.1, ?_⟩, ?_⟩
          · rintro rfl
            rcases hfree y hy.1.1 hzy with h | h
            · exact hy.1.2 h
            · exact hy.2 h
          · rintro rfl
            rcases hfree y hy.1.1 (hab.le.trans hzy) with h | h
            · exact hy.1.2 h
            · exact hy.2 h
        · exact ⟨⟨hoT, fun h => haT.2 h.symm⟩, fun h => hbT.2 h.symm⟩
      exact (Relation.ReflTransGen.head ⟨_, h₁, rfl⟩ (.head ⟨_, h₂, rfl⟩ h₃))
  have hcol := key _ Set.univ rfl (fun _ _ => by simp) isLowerSet_univ (Set.mem_univ _)
  have hred := hcol.neReducesTo (Set.toFinite _)
  rw [Nerve.fullSub_univ] at hred
  have hcol := (hred.isNonevasive (Nerve.isNonevasive_fullSub_of_comparable
    (Set.finite_singleton o) (Set.mem_singleton o)
      fun y hy => Or.inl (Set.mem_singleton_iff.1 hy).le)).collapsible
  have : ContractibleSpace (orderComplex Q).Realization :=
    PreAbstractSimplicialComplex.Collapsible.contractibleSpace_realization hcol
  obtain ⟨e⟩ := nonempty_homotopyEquiv_orbitSpace_faceOrbits hK
  exact e.contractibleSpace

end Matching

end TopComb.SubgroupComplexes
