module

public import TopComb.Nerve.Stable
public import TopComb.PosetProducts.JoinKunneth

/-!
# The homology of joins and suspensions of simplicial complexes

Let `K` and `L` be nonempty simplicial complexes and `R` a commutative ring such that the reduced
homology of `K` with coefficients in `R` is projective, for instance a field.

* `TopComb.PosetProducts.nonempty_simplicialRedHom_join_equiv`: the Künneth theorem
  `H̃_{d + 1}(K * L; R) ≅ ⨁_{p + q = d} H̃_p(K; R) ⊗ H̃_q(L; R)`.
* `TopComb.PosetProducts.subsingleton_simplicialRedHom_join_zero`: `H̃_0(K * L; R) = 0`.
* `TopComb.PosetProducts.finrank_simplicialRedHom_join`: the dimensions over a field.
* `TopComb.PosetProducts.nonempty_simplicialRedHom_suspension_equiv`: over every commutative ring,
  `H̃_{d + 1}` of the suspension of `K` is `H̃_d(K; R)`.

The formula with the classes of cycles is `TopComb.PosetProducts.redHomJoin_homClass`.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. 63 (1956), 430–436.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.PreAbstractSimplicialComplex Finsupp
open scoped TensorProduct DirectSum

universe u v w

namespace TopComb.PosetProducts

open SetChain

variable {α : Type v} {β : Type w} {R : Type u} [CommRing R]
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}

/-- The reduced homology of a complex, computed for a linear order on a set that contains the
vertices. -/
theorem nonempty_simplicialRedHom_equiv_map {κ : Type*} [o : LinearOrder κ] {f : α → κ}
    (hf : Function.Injective f) (K : PreAbstractSimplicialComplex α) (d : ℕ) :
    Nonempty (simplicialRedHom R K d ≃ₗ[R] RedHom R (augFaces (K.map f)) d) := by
  obtain ⟨e⟩ := nonempty_simplicialRedHom_map_equiv (R := R) K hf d
  obtain ⟨e'⟩ := nonempty_simplicialRedHom_equiv (R := R) (K.map f) d
  exact ⟨e.trans e'⟩

/-- A nonempty complex has a vertex. -/
theorem exists_singleton_mem (hK : K ≠ ⊥) : ∃ v, {v} ∈ K := by
  obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hK
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hs).1
  exact ⟨v, singleton_mem_of_mem hs hv⟩

theorem join_ne_bot (hK : K ≠ ⊥) : K.join L ≠ ⊥ := fun h => by
  obtain ⟨v, hv⟩ := exists_singleton_mem hK
  have : ({v} : Finset α).disjSum (∅ : Finset β) ∈ K.join L :=
    PreAbstractSimplicialComplex.disjSum_mem_join_iff.2 ⟨by simp, Or.inr hv, Or.inl rfl⟩
  rw [h] at this
  exact this

/-- The faces of a join, with the vertices of the first complex before those of the second. -/
theorem mem_augFaces_join_lex_iff {α' β' : Type*} [LinearOrder α'] [LinearOrder β']
    [DecidableEq (α' ⊕ β')]
    {f : α → α'} {g : β → β'} {u : Finset (α' ⊕ₗ β')} :
    u ∈ augFaces ((K.join L).map fun x => toLex (Sum.map f g x)) ↔
      ∃ s ∈ augFaces (K.map f), ∃ t ∈ augFaces (L.map g),
        s.map (OrderEmbedding.ofMapLEIff (fun a => (toLex (Sum.inl a) : α' ⊕ₗ β'))
          fun _ _ => Sum.Lex.inl_le_inl_iff).toEmbedding ∪
        t.map (OrderEmbedding.ofMapLEIff (fun b => (toLex (Sum.inr b) : α' ⊕ₗ β'))
          fun _ _ => Sum.Lex.inr_le_inr_iff).toEmbedding = u := by
  classical
  have key (s : Finset α) (t : Finset β) : (s.disjSum t).image (fun x => toLex (Sum.map f g x)) =
      (s.image f).map (OrderEmbedding.ofMapLEIff (fun a => (toLex (Sum.inl a) : α' ⊕ₗ β'))
          fun _ _ => Sum.Lex.inl_le_inl_iff).toEmbedding ∪
        (t.image g).map (OrderEmbedding.ofMapLEIff (fun b => (toLex (Sum.inr b) : α' ⊕ₗ β'))
          fun _ _ => Sum.Lex.inr_le_inr_iff).toEmbedding := by
    ext x
    simp [Finset.mem_disjSum]
  have h := augFaces_map (K.join L) (fun x => (toLex (Sum.map f g x) : α' ⊕ₗ β')) u
  refine Iff.trans (by convert h) ?_
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [← Finset.toLeft_disjSum_toRight (u := w)] at hw ⊢
    obtain ⟨h₁, h₂⟩ := disjSum_mem_augFaces_join.1 hw
    refine ⟨_, (augFaces_map K f _).2 ⟨_, h₁, rfl⟩, _, (augFaces_map L g _).2 ⟨_, h₂, rfl⟩, ?_⟩
    convert (key _ _).symm
  · rintro ⟨s, hs, t, ht, rfl⟩
    obtain ⟨s', hs', rfl⟩ := (augFaces_map K f _).1 hs
    obtain ⟨t', ht', rfl⟩ := (augFaces_map L g _).1 ht
    refine ⟨_, disjSum_mem_augFaces_join.2 ⟨hs', ht'⟩, ?_⟩
    convert key s' t'

/-- **The Künneth theorem for joins of simplicial complexes.** Let `K` and `L` be nonempty complexes
and `R` a commutative ring such that the reduced homology of `K` is projective over `R`; this holds
for every field. Then `H̃_{d + 1}(K * L; R) ≅ ⨁_{p + q = d} H̃_p(K; R) ⊗ H̃_q(L; R)`. The sets of
vertices may be any sets that are small in the universe of `R`, for instance countable. -/
theorem nonempty_simplicialRedHom_join_equiv [Small.{u} α] [Small.{u} β] (hK : K ≠ ⊥) (hL : L ≠ ⊥)
    (hproj : ∀ p, Module.Projective R (simplicialRedHom R K p)) (d : ℕ) :
    Nonempty ((⨁ x : Finset.antidiagonal d,
      simplicialRedHom R K x.1.1 ⊗[R] simplicialRedHom R L x.1.2) ≃ₗ[R]
        simplicialRedHom R (K.join L) (d + 1)) := by
  let oα := Classical.choice (exists_linearOrder (Shrink.{u} α))
  let oβ := Classical.choice (exists_linearOrder (Shrink.{u} β))
  let f := equivShrink.{u} α
  let g := equivShrink.{u} β
  have hK' p := nonempty_simplicialRedHom_equiv_map (R := R) f.injective K p
  have hL' p := nonempty_simplicialRedHom_equiv_map (R := R) g.injective L p
  have hinj : Function.Injective fun x => (toLex (Sum.map f g x) : Shrink.{u} α ⊕ₗ Shrink.{u} β) :=
    toLex.injective.comp (f.injective.sumMap g.injective)
  obtain ⟨e⟩ := nonempty_simplicialRedHom_equiv_map (R := R) hinj (K.join L) (d + 1)
  obtain ⟨v, hv⟩ := exists_singleton_mem hK
  obtain ⟨w, hw⟩ := exists_singleton_mem hL
  have hproj' p : Module.Projective R (RedHom R (augFaces (K.map f)) p) :=
    have := hproj p
    Module.Projective.of_equiv (hK' p).some
  obtain ⟨F, -⟩ := exists_redHomJoinEquiv R (fun a b => Sum.Lex.inl_lt_inr a b) augFaces_down
    augFaces_down (fun u => mem_augFaces_join_lex_iff (K := K) (L := L) (f := f) (g := g))
    (v := f v) (Or.inr (mem_map_iff.2 ⟨{v}, hv, by simp⟩))
    (w := g w) (Or.inr (mem_map_iff.2 ⟨{w}, hw, by simp⟩)) hproj' d
  exact ⟨(DFinsupp.mapRange.linearEquiv fun x : Finset.antidiagonal d =>
    TensorProduct.congr (hK' x.1.1).some (hL' x.1.2).some).trans (F.trans e.symm)⟩

/-- The join of two nonempty complexes is connected: `H̃_0(K * L; R) = 0`. -/
theorem subsingleton_simplicialRedHom_join_zero (hK : K ≠ ⊥) (hL : L ≠ ⊥) :
    Subsingleton (simplicialRedHom R (K.join L) 0) := by
  classical
  obtain ⟨v, hv⟩ := exists_singleton_mem hK
  obtain ⟨w, hw⟩ := exists_singleton_mem hL
  have h : IsAcyclicBelow R (K.join L) (1 + 1) :=
    IsAcyclicBelow.join (isAcyclicBelow_one_of_mem hv) (isAcyclicBelow_one_of_mem hw)
  have hm : ({v} : Finset α).disjSum {w} ∈ K.join L :=
    PreAbstractSimplicialComplex.disjSum_mem_join_iff.2 ⟨by simp, Or.inr hv, Or.inr hw⟩
  exact (isAcyclicBelow_iff_subsingleton hm (1 + 1)).1 h 0 one_lt_two

theorem finrank_directSum_antidiagonal {k : Type*} [Field k] {V W : ℕ → Type*}
    [∀ p, AddCommMonoid (V p)] [∀ p, Module k (V p)] [∀ p, Module.Finite k (V p)]
    [∀ p, Module.Free k (V p)] [∀ p, AddCommMonoid (W p)] [∀ p, Module k (W p)]
    [∀ p, Module.Finite k (W p)] [∀ p, Module.Free k (W p)] (d : ℕ) :
    Module.finrank k (⨁ x : Finset.antidiagonal d, V x.1.1 ⊗[k] W x.1.2) =
      ∑ x ∈ Finset.antidiagonal d, Module.finrank k (V x.1) * Module.finrank k (W x.2) := by
  rw [Module.finrank_directSum, ← Finset.sum_coe_sort (Finset.antidiagonal d)]
  exact Finset.sum_congr rfl fun x _ => Module.finrank_tensorProduct

theorem finrank_directSum_simplicialRedHom {k : Type*} [Field k]
    (hfK : ∀ p, Module.Finite k (simplicialRedHom k K p))
    (hfL : ∀ q, Module.Finite k (simplicialRedHom k L q)) (d : ℕ) :
    Module.finrank k (⨁ x : Finset.antidiagonal d,
      simplicialRedHom k K x.1.1 ⊗[k] simplicialRedHom k L x.1.2) = ∑ x ∈ Finset.antidiagonal d,
        Module.finrank k (simplicialRedHom k K x.1) *
        Module.finrank k (simplicialRedHom k L x.2) := by
  have h₁ p : Module.Free k (simplicialRedHom k K p) := inferInstance
  have h₂ q : Module.Free k (simplicialRedHom k L q) := inferInstance
  exact finrank_directSum_antidiagonal (V := fun p => simplicialRedHom k K p)
    (W := fun q => simplicialRedHom k L q) d

/-- **The Betti numbers of a join** over a field:
`dim H̃_{d + 1}(K * L) = ∑_{p + q = d} dim H̃_p(K) · dim H̃_q(L)` for nonempty complexes `K` and `L`
with finite-dimensional homology. -/
theorem finrank_simplicialRedHom_join {k : Type u} [Field k] [Small.{u} α] [Small.{u} β]
    (hK : K ≠ ⊥) (hL : L ≠ ⊥) (hfK : ∀ p, Module.Finite k (simplicialRedHom k K p))
    (hfL : ∀ q, Module.Finite k (simplicialRedHom k L q)) (d : ℕ) :
    Module.finrank k (simplicialRedHom k (K.join L) (d + 1)) =
      ∑ x ∈ Finset.antidiagonal d,
        Module.finrank k (simplicialRedHom k K x.1) *
        Module.finrank k (simplicialRedHom k L x.2) := by
  obtain ⟨e⟩ := nonempty_simplicialRedHom_join_equiv (R := k) hK hL (fun p => inferInstance) d
  exact e.finrank_eq.symm.trans (finrank_directSum_simplicialRedHom hfK hfL d)

/-! ### Suspensions -/

section Suspension

theorem card_eq_one_of_mem_sphereZero {s : Finset Bool} (hs : s ∈ Nerve.sphereZero) :
    s.card = 1 := by
  rcases Nerve.mem_sphereZero.1 hs with rfl | rfl <;> rfl

theorem faces_sphereZero_eq_empty (d : ℕ) : faces (augFaces Nerve.sphereZero) (d + 2) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun s hs => ?_
  rcases hs with ⟨rfl | hs, h⟩
  · simp at h
  · have := card_eq_one_of_mem_sphereZero hs
    omega

variable (R)

theorem bd_single_vertex [LinearOrder α] (v : α) (a : R) : bd R (single {v} a) = single ∅ a := by
  rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, bd_single_singleton,
    Finsupp.smul_single]

/-- The reduced homology of the zero-sphere vanishes in positive degrees. -/
theorem subsingleton_redHom_sphereZero (d : ℕ) :
    Subsingleton (RedHom R (augFaces Nerve.sphereZero) (d + 1)) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := homClass_surjective _ a
  obtain ⟨y, rfl⟩ := homClass_surjective _ b
  have key (z : cycles R (augFaces Nerve.sphereZero) (d + 1)) : z = 0 := by
    have h := z.2.1
    rw [faces_sphereZero_eq_empty, Finsupp.supported_empty] at h
    exact Subtype.ext h
  rw [key x, key y]

/-- The fundamental cycles of the zero-sphere. -/
def sphereZeroCycle : R →ₗ[R] cycles R (augFaces Nerve.sphereZero) 0 :=
  LinearMap.codRestrict _ (Finsupp.lsingle {true} - Finsupp.lsingle {false}) fun a => by
    refine ⟨?_, ?_⟩
    · exact Submodule.sub_mem _
        (Finsupp.single_mem_supported R _ ⟨.inr (Nerve.mem_sphereZero.2 (.inr rfl)), rfl⟩)
        (Finsupp.single_mem_supported R _ ⟨.inr (Nerve.mem_sphereZero.2 (.inl rfl)), rfl⟩)
    · change bd R (single {true} a - single {false} a) = 0
      rw [map_sub, bd_single_vertex, bd_single_vertex, sub_self]

/-- `H̃_0(S⁰; R) ≅ R`. -/
def redHomSphereZeroEquiv :
    R ≃ₗ[R] RedHom R (augFaces Nerve.sphereZero) 0 :=
  LinearEquiv.ofBijective (homClass R (augFaces Nerve.sphereZero) 0 ∘ₗ sphereZeroCycle R) (by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      have h := homClass_eq_zero_iff.1 ha
      rw [boundaries, faces_sphereZero_eq_empty, Finsupp.supported_empty, Submodule.map_bot,
        Submodule.mem_bot] at h
      have h' := DFunLike.congr_fun h {true}
      simpa [sphereZeroCycle] using h'
    · intro b
      obtain ⟨z, rfl⟩ := homClass_surjective _ b
      refine ⟨z.1 {true}, congrArg (homClass R _ 0) (Subtype.ext ?_)⟩
      have hz (s : Finset Bool) (h : z.1 s ≠ 0) : s = {false} ∨ s = {true} := by
        obtain ⟨rfl | hs, h'⟩ := (supp_iff R).1 z.2.1 s h
        · simp at h'
        · exact Nerve.mem_sphereZero.1 hs
      have hsum : z.1 = single {true} (z.1 {true}) + single {false} (z.1 {false}) := by
        ext s
        by_cases h₁ : s = {true}
        · subst h₁; simp
        by_cases h₂ : s = {false}
        · subst h₂; simp
        · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h₁, Finsupp.single_eq_of_ne h₂, add_zero]
          by_contra h
          exact (hz s h).elim h₂ h₁
      have hb : z.1 {true} + z.1 {false} = 0 := by
        have h := z.2.2
        rw [SetLike.mem_coe, LinearMap.mem_ker, hsum, map_add, bd_single_vertex, bd_single_vertex,
          ← Finsupp.single_add, Finsupp.single_eq_zero] at h
        exact h
      change single {true} (z.1 {true}) - single {false} (z.1 {true}) = z.1
      conv_rhs => rw [hsum]
      rw [← neg_eq_of_add_eq_zero_right hb, Finsupp.single_neg, sub_eq_add_neg])

variable {R}

/-- **The homology of a suspension**: `H̃_{d + 1}(ΣK; R) ≅ H̃_d(K; R)` for a nonempty complex `K`
and every commutative ring `R`. -/
theorem nonempty_simplicialRedHom_suspension_equiv [Small.{u} α] (hK : K ≠ ⊥) (d : ℕ) :
    Nonempty (simplicialRedHom R (Nerve.suspension K) (d + 1) ≃ₗ[R] simplicialRedHom R K d) := by
  classical
  have hS : Nerve.sphereZero ≠ ⊥ := fun h => by
    have : ({true} : Finset Bool) ∈ Nerve.sphereZero := Nerve.mem_sphereZero.2 (.inr rfl)
    rw [h] at this
    exact this
  have h₀ : simplicialRedHom R Nerve.sphereZero 0 ≃ₗ[R] R :=
    (nonempty_simplicialRedHom_equiv Nerve.sphereZero 0).some.trans (redHomSphereZeroEquiv R).symm
  have h₁ (p : ℕ) : Subsingleton (simplicialRedHom R Nerve.sphereZero (p + 1)) :=
    have := subsingleton_redHom_sphereZero R p
    (nonempty_simplicialRedHom_equiv (R := R) Nerve.sphereZero (p + 1)).some.injective.subsingleton
  have hproj (p : ℕ) : Module.Projective R (simplicialRedHom R Nerve.sphereZero p) := by
    cases p with
    | zero => exact Module.Projective.of_equiv h₀.symm
    | succ p => infer_instance
  obtain ⟨e⟩ := nonempty_simplicialRedHom_join_equiv (R := R) hS hK hproj d
  obtain ⟨e'⟩ := nonempty_simplicialRedHom_map_equiv (R := R) (K.join Nerve.sphereZero)
    (Equiv.sumComm α Bool).injective (d + 1)
  rw [Nerve.map_join_comm] at e'
  let i : Unit → Finset.antidiagonal d := fun _ => ⟨(0, d), by simp⟩
  obtain ⟨F, -⟩ := exists_directSum_equiv_of_subsingleton (R := R) i
    (fun _ _ _ => rfl)
    (fun x => simplicialRedHom R Nerve.sphereZero x.1.1 ⊗[R] simplicialRedHom R K x.1.2) (by
      rintro ⟨⟨p, q⟩, h⟩ hx
      rcases p with _ | p
      · refine (hx () (Subtype.ext (Prod.ext rfl ?_))).elim
        simpa [i] using (Finset.mem_antidiagonal.1 h).symm
      · have := h₁ p
        infer_instance)
  exact ⟨e'.trans (e.symm.trans (F.symm.trans ((DirectSum.lid R
    (simplicialRedHom R Nerve.sphereZero 0 ⊗[R] simplicialRedHom R K d) Unit).trans
    ((TensorProduct.congr h₀ (.refl R _)).trans (TensorProduct.lid R _)))))⟩

end Suspension

end TopComb.PosetProducts
