module

public import TopComb.HomPlus.ArcComponents
public import TopComb.HomPlus.ArcRepresentatives
public import TopComb.HomPlus.FirstPageFull
public import TopComb.HomPlus.SecondPageComplete

/-!
# Chapter 20, Section 3: cohomology generators and arc pictures

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 20.3, pp. 356–358.

**Notation.** The vertices `1, …, m` of the cycle `C_m` are the elements `0, …, m - 1` of `Fin m`,
with addition modulo `m`, and the vertices of `K_n` are the elements of `Fin n`; the vertex `n` is
`ω`, with `ω.val + 1 = n`. The coefficients are a module `M` over a commutative ring `R`, and the
signs are those of Section 20.6; the statements of Section 20.3, with coefficients in `ℤ₂`, are the
case in which `x + x = 0` for all `x` in `M`.

**The spectral sequence** is the one of Section 20.2 for `T = C_m` and `G = K_n`; its entries
`E_r^{p,q}` are the modules `((homPlusSS C_m K_n M).spectralSequence.page r).X (p, q)`. The columns
`p ≤ m - 2` belong to the sets `S ≠ V(C_m)`. The simplices of `Hom₊(C_m, K_n)` whose support is not
`V(C_m)` form the complex `cycleProper m n`, and `secondEntry m n R M p q` is the entry `E₂^{p,q}`
for this complex; it agrees with the entry for `Hom₊(C_m, K_n)` in the columns `p ≤ m - 3`.

**Arc pictures.** An arc picture `(S, A)` is encoded as the pair `(S, A_•)` of `S` and the set of
the first vertices of the marked arcs (`ArcPicture m`), see `definition_20_11_equiv`.
-/

@[expose] public section

open Finset CategoryTheory
open TopComb TopComb.JoinComplex

namespace CombinatorialAlgebraicTopology

variable {m : ℕ} [NeZero m] {n : ℕ} {R : Type} [CommRing R] {M : ModuleCat.{0} R} {ω : Fin n}
  {S V : Finset (Fin m)} {p q t : ℕ}

/-! ### The language of arcs -/

/-- The arcs of a proper subset `S` of `V(C_m)` (p. 356): `a` is the set of the vertices of a
connected component of `C_m[S]`, and it has at least two elements. -/
def IsArc (S a : Finset (Fin m)) : Prop :=
  2 ≤ #a ∧ ∃ c : ((SimpleGraph.cycleGraph m).induce (S : Set (Fin m))).ConnectedComponent,
    (a : Set (Fin m)) = Subtype.val '' c.supp

/-- **Definition 20.11** (p. 356): a `t`-arc picture is a pair `(S, A)` of a proper subset `S` of
`V(C_m)` and a set `A` of `t` different arcs of `C_m[S]`. The book requires `t ≥ 1`. -/
def definition_20_11 (m t : ℕ) [NeZero m] : Type :=
  {P : Finset (Fin m) × Finset (Finset (Fin m)) //
    P.1 ≠ univ ∧ (∀ a ∈ P.2, IsArc P.1 a) ∧ #P.2 = t}

/-- **Definition 20.11** (p. 356), encoding: for `t ≥ 1` the `t`-arc pictures correspond to the
pairs `(S, A_•)` of a proper subset `S` of `V(C_m)` and a set of `t` first vertices of arcs of `S`.
-/
noncomputable def definition_20_11_equiv (hm : 2 ≤ m) (ht : 1 ≤ t) :
    definition_20_11 m t ≃ {i : ArcPicture m // #i.reps = t} :=
  (Equiv.subtypeEquivRight fun P => and_congr_right fun hS => and_congr_left' (by
    rw [subset_iff]
    exact forall₂_congr fun a _ => (mem_arcs_iff hm hS a).symm)).trans (markedArcEquiv ht)

/-- The set `S` is not changed by the encoding, and the marked arcs are the arcs that begin with the
elements of `A_•`. -/
theorem definition_20_11_equiv_apply (hm : 2 ≤ m) (ht : 1 ≤ t) (P : definition_20_11 m t) :
    (definition_20_11_equiv hm ht P).1.verts = P.1.1 ∧
      (definition_20_11_equiv hm ht P).1.reps.image (arcOf P.1.1) = P.1.2 :=
  ⟨rfl, image_arcOf_markedArcEquiv ht _⟩

/-- The first vertex `a_•` of an arc `a` (p. 356): the elements of `A_•` are the vertices `v ∈ S`
with `v - 1 ∉ S` and `v + 1 ∈ S`, and the arc that begins with `v` is the arc of `S` to which `v`
belongs. -/
theorem first_vertices (hm : 2 ≤ m) (hS : S ≠ univ) (v : Fin m) :
    v ∈ leftEnds S ↔ v - 1 ∉ S ∧ v ∈ arcOf S v ∧ IsArc S (arcOf S v) := by
  constructor
  · intro h
    exact ⟨(mem_leftEnds.1 h).2.1, mem_arcOf_self h,
      (mem_arcs_iff hm hS _).1 (mem_image_of_mem _ h)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨r, hr, h⟩ := mem_image.1 ((mem_arcs_iff hm hS _).2 h₃)
    rw [← h] at h₂
    have h₄ := (mem_arcOf.1 h₂).2
    rw [arcRoot_of_notMem h₁] at h₄
    exact h₄ ▸ hr

/-- The set `Â` (p. 356): it is the union of the sets `â` for `a ∈ A`, and `â` consists of the
vertices of `a` and of the vertices next to them. -/
theorem marked_hull (hm : 2 ≤ m) (ht : 1 ≤ t) (P : definition_20_11 m t) (x : Fin m) :
    x ∈ markedHull P.1.1 (definition_20_11_equiv hm ht P).1.reps ↔
      ∃ a ∈ P.1.2, x ∈ a ∨ x - 1 ∈ a ∨ x + 1 ∈ a := by
  rw [markedHull_eq_biUnion, mem_biUnion, ← (definition_20_11_equiv_apply hm ht P).2]
  simp only [mem_arcHull, mem_image, exists_exists_and_eq_and]

/-! ### The cohomology generators -/

omit [NeZero m] in
/-- **Display (20.7)** (p. 356): the cochain `σ_V^S`, multiplied by a coefficient `x`. Its value at
a simplex `η` with support `S` is `x` if `η(v) = [n - 1]` for all `v ∈ V` and `|η(w)| = 1` for all
`w ∈ S ∖ V`, and `0` otherwise. In the book `V` is a set of representatives of the arcs in `A`. -/
theorem display_20_7 (S V : Finset (Fin m)) (ω : Fin n) (x : M) {η : Fin m → Finset (Fin n)}
    (hη : η ∈ cyclePlus m (Fin n)) (hS : supp η = S) :
    arcCochain (cyclePlus m (Fin n)) S ω V x η =
      if (∀ v ∈ V, η v = univ.erase ω) ∧ ∀ w ∈ S, w ∉ V → #(η w) = 1 then x else 0 :=
  (patternCochain_apply x hη hS).trans (ite_congr rfl (fun _ => rfl) fun _ => rfl)

/-- The text after display (20.7) (pp. 356–357): `σ_V^S` is a cocycle on the simplices with support
`S`, that is, a cocycle of `Hom₊(C_m[S], K_n)` that vanishes on the simplices whose support is not
`S`. This holds for all coefficients and also for `S = V(C_m)`. -/
theorem display_20_7_cocycle (hm : 2 ≤ m) (hV : ∀ v ∈ V, v - 1 ∈ S ∨ v + 1 ∈ S) (x : M) :
    suppCob (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω V x) = 0 :=
  suppCob_arcCochain_cyclePlus hm hV x

/-- The text after display (20.7) (p. 357): for coefficients with `x + x = 0` the class of `σ_V^S`
does not depend on the choice of the representatives, that is, `[σ_V^S] = [σ_{A_•}^S]`. For the
other coefficients the classes agree up to a sign, which depends on `S`, `V` and `n`. -/
theorem display_20_7_representatives (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n) (hS : S ≠ univ)
    (hV : V ⊆ S) (hV' : ∀ v ∈ V, v - 1 ∈ S ∨ v + 1 ∈ S) (hinj : Set.InjOn (arcRoot S) V) :
    (∃ s : ℕ, ∀ (M : Type) [AddCommGroup M] (x : M),
      Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω V x)
        ((-1 : ℤ) ^ s • arcCochain (cyclePlus m (Fin n)) S ω (V.image (arcRoot S)) x)) ∧
    ∀ (M : Type) [AddCommGroup M], (∀ x : M, x + x = 0) → ∀ x : M,
      Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω V x)
        (arcCochain (cyclePlus m (Fin n)) S ω (V.image (arcRoot S)) x) :=
  ⟨exists_cohomologous_arcRoot hm hn hω hS hV hV' hinj,
    fun _ _ hM x => cohomologous_arcRoot_of_add_self hm hn hω hS hV hV' hinj hM x⟩

/-- The generators (p. 356): for `S ≠ V(C_m)` every cocycle on the simplices with support `S` is
cohomologous to a sum `∑ σ_{A_•}^S(c(A))` over the sets `A` of arcs of `S`, and such a sum is a
coboundary only if all coefficients `c(A)` are zero. -/
theorem display_20_7_basis (hm : 3 ≤ m) (hn : 3 ≤ n) (hS : S ≠ univ) :
    (∀ f : (Fin m → Finset (Fin n)) → M, Supported (cyclePlus m (Fin n)) S f →
      suppCob (cyclePlus m (Fin n)) S f = 0 → ∃ c : Finset (Fin m) → M,
        Cohomologous (cyclePlus m (Fin n)) S f
          (∑ V ∈ (leftEnds S).powerset, arcCochain (cyclePlus m (Fin n)) S ω V (c V))) ∧
    ∀ c : Finset (Fin m) → M, Cohomologous (cyclePlus m (Fin n)) S
      (∑ V ∈ (leftEnds S).powerset, arcCochain (cyclePlus m (Fin n)) S ω V (c V)) 0 →
        ∀ V ⊆ leftEnds S, c V = 0 := by
  obtain ⟨h₁, h₂⟩ := hasArcBasis_cyclePlus (W := Fin n) (M := M) (ω := ω) hm
    (by rwa [Fintype.card_fin]) hS
  refine ⟨fun f hf hf' => ?_, fun c ⟨g, hg, h⟩ V hV => ?_⟩
  · obtain ⟨c, g, hg, h⟩ := h₁ f hf hf'
    exact ⟨c, g, hg, h⟩
  · rw [zero_add] at h
    exact h₂ c g hg h V (mem_powerset.2 hV)

/-- **The generators of `E₁^{p,q}`** (p. 356): for `p + 1 < m` the entry `E₁^{p,q}` is isomorphic to
the module of the functions on the arc pictures `(S, A)` with `|S| = p + 1` and `|A| (n - 2) = q`.
The element for the function `c` is represented by the cochain `∑ σ_{A_•}^S(c(S, A))`. In
particular, `E₁^{p,q}` is zero if `q` is not divisible by `n - 2`, and in the row `q = 0` the
generators are the sets `S` without marked arcs. -/
theorem first_page_generators (hm : 3 ≤ m) (hn : 3 ≤ n) (ω : Fin n) (hp : p + 1 < m) :
    ∃ e : arcCochains n R M (fun _ : ArcPicture m => True) p q ≃ₗ[R]
        ((homPlusSS (SimpleGraph.cycleGraph m).Adj (⊤ : SimpleGraph (Fin n)).Adj
          M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)),
      ∀ c, ∃ hx, e c = firstClass (p := p) (q := q) (N := p + q) R (cyclePlus m (Fin n)) M
        (Nat.cast_add p q).symm ⟨fun η => ∑ i : ArcPicture m,
          arcCochain (cyclePlus m (Fin n)) i.verts ω i.reps (c.1 i) η.1, hx⟩ := by
  refine ⟨fullFirstPageEquiv R M p q (p + q) ω hm hn rfl hp, fun c => ?_⟩
  obtain ⟨hx, h⟩ := fullFirstPageEquiv_apply (ω := ω) hm hn rfl hp c
  have h' : (fun η : (cyclePlus m (Fin n)).Cell (p + q) => picSum M ω c.1 η.1) =
      fun η => ∑ i : ArcPicture m,
        arcCochain (cyclePlus m (Fin n)) i.verts ω i.reps (c.1 i) η.1 := by
    funext η
    rw [picSum_apply, Finset.sum_apply]
    exact sum_congr rfl fun i _ => by rw [picCochain_eq]
  exact ⟨h' ▸ hx, h.trans (congrArg _ (Subtype.ext h'))⟩

/-! ### The first differential -/

open scoped Classical in
/-- **Display (20.8)** (p. 357): for coefficients with `x + x = 0`, for an arc picture `i = (S, A)`
with `|S| = p + 1 ≤ m - 2`, the differential `d₁` maps `[σ_{A_•}^S]` to the sum of the classes
`[σ_{A_•}^{S ∪ {w}}]` over the vertices `w ∉ S` for which the marked arcs stay in different arcs of
`S ∪ {w}`. The set `A_•` on the right side belongs to the arcs of `S ∪ {w}`; `IsEnlargement j i w`
says that `j` is this arc picture. -/
theorem display_20_8 (hm : 3 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n) (hM : ∀ x : M, x + x = 0)
    (hp : p + 1 < m) (hp' : p + 1 + 1 < m) :
    ∀ (i : ArcPicture m) (x : M) (hi : Pi.single i x ∈ arcCochains n R M (fun _ => True) p q),
      ∃ hj, ((homPlusSS (SimpleGraph.cycleGraph m).Adj (⊤ : SimpleGraph (Fin n)).Adj
          M).spectralSequence.page 1).d ((p : ℤ), (q : ℤ)) (((p + 1 : ℕ) : ℤ), (q : ℤ))
          (fullFirstPageEquiv R M p q (p + q) ω hm hn rfl hp ⟨Pi.single i x, hi⟩) =
        fullFirstPageEquiv R M (p + 1) q (p + q + 1) ω hm hn (by omega) hp'
          ⟨∑ j : ArcPicture m with ∃ w, IsEnlargement j i w, Pi.single j x, hj⟩ := by
  intro i x hi
  have h := d_fullFirstPageEquiv hm hn hω rfl (by omega : p + 1 + q = p + q + 1) hp hp'
    ⟨Pi.single i x, hi⟩
  have h' : (arcCochainsD R M p q isUpClosed_true ⟨Pi.single i x, hi⟩).1 =
      ∑ j : ArcPicture m with ∃ w, IsEnlargement j i w, Pi.single j x := by
    change arcD m n M (Pi.single i x) = _
    funext j
    rw [arcD_apply, Finset.sum_apply, sum_eq_single_of_mem i (mem_univ i)
      fun k _ hk => by rw [Pi.single_eq_of_ne hk, smul_zero], Pi.single_eq_same]
    by_cases hj : ∃ w, IsEnlargement j i w
    · rw [sum_eq_single_of_mem j (mem_filter.2 ⟨mem_univ _, hj⟩)
        fun k _ hk => Pi.single_eq_of_ne hk.symm _, Pi.single_eq_same]
      obtain ⟨w, hw⟩ := hj
      rw [arcIncidence_eq hw, neg_one_pow_smul_of_add_self hM]
    · rw [arcIncidence_eq_zero fun w hw => hj ⟨w, hw⟩, zero_smul]
      refine (sum_eq_zero fun k hk => Pi.single_eq_of_ne (fun h => hj ?_) _).symm
      exact h ▸ (mem_filter.1 hk).2
  exact ⟨h' ▸ (arcCochainsD R M p q isUpClosed_true ⟨Pi.single i x, hi⟩).2,
    h.trans (congrArg _ (Subtype.ext h'))⟩

omit [NeZero m] in
/-- **Display (20.8)** (p. 357) for the cochains, also for `|S| = m - 1`: for coefficients with
`x + x = 0` the restriction of the coboundary of `σ_V^S` to the simplices with support `S ∪ {w}` is
`σ_V^{S ∪ {w}}`. If two elements of `V` lie in one arc of `S ∪ {w} ≠ V(C_m)`, then its class is
zero; see `display_20_8_united`. -/
theorem display_20_8_cochains (hn : 2 ≤ n) {w : Fin m} (hw : w ∉ S) (hV : V ⊆ S)
    (hM : ∀ x : M, x + x = 0) (x : M) :
    cut (cyclePlus m (Fin n)) (insert w S)
        (totalCob (Fin m) (Fin n) M (arcCochain (cyclePlus m (Fin n)) S ω V x)) =
      arcCochain (cyclePlus m (Fin n)) (insert w S) ω V x := by
  rw [cut_totalCob_arcCochain hn hw hV, ← map_zsmul, neg_one_pow_smul_of_add_self hM]

/-- The vertices `w` that unite two marked arcs do not occur in display (20.8) (p. 357): then the
class of `σ_{A_•}^{S ∪ {w}}` is zero, for all coefficients. -/
theorem display_20_8_united (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n) {w : Fin m}
    (hS : insert w S ≠ univ) (hV : V ⊆ leftEnds S)
    (h : #(V.image (arcRoot (insert w S))) ≠ #V) (x : M) :
    Cohomologous (cyclePlus m (Fin n)) (insert w S)
      (arcCochain (cyclePlus m (Fin n)) (insert w S) ω V x) 0 :=
  (cohomologous_image_arcRoot hm hn hω hS hV).1 h M x

/-! ### The first reduction -/

/-- The complex `(A_t^*, d₁)` (p. 357): the functions on the arc pictures `(S, A)` with `|A| = t`
and `Â = V(C_m)`, in degree `|S| - 1`. This is a subcomplex of the row `t (n - 2)` of the first
page, `arcRowComplex`, in the columns `p ≤ m - 2`. -/
noncomputable abbrev reducedComplex (m n t : ℕ) [NeZero m] (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (hm : 3 ≤ m) (hn : 3 ≤ n) : CochainComplex (ModuleCat.{0} R) ℕ :=
  fullArcComplex (n := n) m R M (t * (n - 2)) hm hn

/-- **Proposition 20.12**, display (20.9) (p. 357), for `t ≥ 1` and the columns `p ≤ m - 2`: the
inclusion of `A_t^*` into the row `t (n - 2)` of the first page induces isomorphisms of the
cohomology. This holds for all coefficients. -/
theorem proposition_20_12 (hm : 3 ≤ m) (hn : 3 ≤ n) (ht : 1 ≤ t) :
    QuasiIso (fullArcInclusion (n := n) m R M (t * (n - 2)) hm hn) :=
  quasiIso_fullArcInclusion hm hn ht

/-- **Display (20.9)** (p. 357): for `t ≥ 1` the entry `E₂^{p,t(n-2)}` is isomorphic to
`H^p(A_t^*)`, for the complex of the simplices whose support is not `V(C_m)`. For `p ≤ m - 3` this
is the entry for `Hom₊(C_m, K_n)`. -/
theorem display_20_9 (hm : 3 ≤ m) (hn : 3 ≤ n) (ht : 1 ≤ t) :
    Nonempty (secondEntry m n R M p (t * (n - 2)) ≃ₗ[R]
      (reducedComplex m n t R M hm hn).homology p) ∧
    (p + 2 < m → Nonempty (((homPlusSS (SimpleGraph.cycleGraph m).Adj (⊤ : SimpleGraph (Fin n)).Adj
        M).spectralSequence.page 2).X ((p : ℤ), ((t * (n - 2) : ℕ) : ℤ)) ≃ₗ[R]
      (reducedComplex m n t R M hm hn).homology p)) := by
  have := proposition_20_12 (R := R) (M := M) hm hn ht
  obtain ⟨e⟩ := nonempty_secondEntry_equiv_homology (R := R) (M := M) (p := p) (q := t * (n - 2))
    hm hn
  have e' := e.trans (isoOfQuasiIsoAt
    (fullArcInclusion (n := n) m R M (t * (n - 2)) hm hn) p).symm.toLinearEquiv
  refine ⟨⟨e'⟩, fun hp => ?_⟩
  obtain ⟨e''⟩ := nonempty_fullEntry_equiv (R := R) (M := M) (q := t * (n - 2)) (n := n) hp
  exact ⟨e''.trans e'⟩

end CombinatorialAlgebraicTopology
