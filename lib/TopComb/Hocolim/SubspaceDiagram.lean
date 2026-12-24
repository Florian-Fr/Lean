module

public import TopComb.Hocolim.PosetDiagrams
public import TopComb.Nerve.LevelN
public import TopComb.Simplicial.StraightLine

/-!
# Diagrams of subspaces

Let `P` be a partially ordered set and let `A : P → Set X` be an antitone family of subsets of a
topological space `X`. The subspaces `A p` with the inclusions `A p → A q` for `p > q` form a
diagram over the order complex of `P`. A point of its homotopy colimit is given by a point `α` of
the order complex and a point `x` of `X` that lies in `A p` for all vertices `p` of the simplex that
contains `α` in its interior.

## Main definitions and statements

* `TopComb.subspaceDiagram`: the diagram;
* `TopComb.subspaceColimMap`: the map of the colimit to `X`;
  `TopComb.isHomeomorph_subspaceColimMap_iff`: for a covering of `X` by a family of subsets that is
  directed at every point, it is a homeomorphism exactly when the topology of `X` is coherent with
  the family;
* `TopComb.subspaceBase`, `TopComb.subspaceProj`: the projections of the homotopy colimit to the
  order complex and to `X`;
* `TopComb.subspaceHocolim_ext`, `TopComb.exists_subspaceHocolim`: the points of the homotopy
  colimit are the pairs described above;
* `TopComb.continuous_subspaceHocolim`: a criterion for the continuity of a map into the homotopy
  colimit.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 15.4.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite Convexity Topology Filter TauCeti
open TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex TopComb.Simplicial TopComb.Nerve

open scoped Simplicial

namespace TopComb

open GluingData ArrowPicture TrispDiagram

variable {P : Type u} [PartialOrder P] {X : Type u} [TopologicalSpace X] {A : P → Set X}

/-- **The diagram of an antitone family of subspaces** over a poset: the space at `p` is `A p`, and
the maps are the inclusions. -/
def subspaceDiagram (hA : Antitone A) : (ofPoset P).Diagram TopCat.{u} where
  obj p := TopCat.of (A p)
  map α := TopCat.ofHom ⟨Set.inclusion (hA α.down.down.le), continuous_inclusion _⟩
  map_comp _ := rfl

variable (hA : Antitone A)

theorem subspaceDiagram_eqToHom {p q : P} (h : p = q) (x : A p) :
    (eqToHom (congrArg (subspaceDiagram hA).obj h) x : A q).1 = x.1 := by
  subst h
  rfl

variable {hA} in
/-- The point of `X` given by a point of a space of the diagram. -/
def subspaceDiagramVal {v : (ofPoset P).nerve.Simplex 0}
    (x : (subspaceDiagram hA).toTrisp.obj v) : X :=
  (show A (Chain.obj v 0) from x).1

variable {hA} in
theorem subspaceDiagramVal_mem {v : (ofPoset P).nerve.Simplex 0}
    (x : (subspaceDiagram hA).toTrisp.obj v) : subspaceDiagramVal x ∈ A (Chain.obj v 0) :=
  (show A (Chain.obj v 0) from x).2

variable {hA} in
theorem subspaceDiagramVal_injective {v : (ofPoset P).nerve.Simplex 0}
    {x y : (subspaceDiagram hA).toTrisp.obj v}
    (h : subspaceDiagramVal x = subspaceDiagramVal y) : x = y :=
  Subtype.ext (p := (· ∈ A (Chain.obj v 0))) h

variable {hA} in
theorem continuous_subspaceDiagramVal {v : (ofPoset P).nerve.Simplex 0} :
    Continuous (subspaceDiagramVal : (subspaceDiagram hA).toTrisp.obj v → X) :=
  continuous_subtype_val (p := (· ∈ A (Chain.obj v 0)))

/-- The maps of the diagram over the order complex are inclusions. -/
theorem subspaceDiagram_map_val {v w : (ofPoset P).nerve.Simplex 0} (e : (ofPoset P).nerve.Edge v w)
    (x : (subspaceDiagram hA).toTrisp.obj v) :
    subspaceDiagramVal ((subspaceDiagram hA).toTrisp.map e x) = subspaceDiagramVal x := by
  have h₁ := (vertex_eq_vertexOf (A := ofPoset P) e.1 1).symm.trans e.2.2
  have h₀ := e.2.1.symm.trans (vertex_eq_vertexOf (A := ofPoset P) e.1 0)
  exact (subspaceDiagram_eqToHom hA (congrArg (fun c : (ofPoset P).Chain 0 => c.obj 0) h₁)
    _).trans (subspaceDiagram_eqToHom hA (congrArg (fun c : (ofPoset P).Chain 0 => c.obj 0) h₀) x)

/-! ### The colimit -/

/-- The inclusion of a space of the diagram into `X`. -/
def subspaceDiagramInclusion (v : (ofPoset P).nerve.Simplex 0) :
    (subspaceDiagram hA).toTrisp.obj v ⟶ TopCat.of X :=
  TopCat.ofHom ⟨subspaceDiagramVal (hA := hA), continuous_subspaceDiagramVal⟩

/-- **The map of the colimit of a diagram of subspaces to the space**, induced by the inclusions. -/
def subspaceColimMap : colim (subspaceDiagram hA).toTrisp ⟶ TopCat.of X :=
  colimDesc (subspaceDiagramInclusion hA) fun e => by
    ext x
    exact subspaceDiagram_map_val hA e x

theorem subspaceColimMap_colimι (v : (ofPoset P).nerve.Simplex 0)
    (x : (subspaceDiagram hA).toTrisp.obj v) :
    subspaceColimMap hA (colimι (subspaceDiagram hA).toTrisp v x) = subspaceDiagramVal x := rfl

theorem colimι_eq_of_le {p q : P} (h : p ≤ q) (x : A q) :
    colimι (subspaceDiagram hA).toTrisp (vertexOf (A := ofPoset P) q) x =
      colimι (subspaceDiagram hA).toTrisp (vertexOf (A := ofPoset P) p)
        (⟨x.1, hA h x.2⟩ : A p) := by
  obtain rfl | h := h.eq_or_lt
  · rfl
  · refine (map_colimι_apply (subspaceDiagram hA).toTrisp
      (arrowEdge (A := ofPoset P) (a := q) (b := p) (posetArrow h)) x).symm.trans ?_
    exact congrArg _ (subspaceDiagramVal_injective (subspaceDiagram_map_val hA
      (arrowEdge (A := ofPoset P) (a := q) (b := p) (posetArrow h)) _))

theorem range_subspaceColimMap : Set.range (subspaceColimMap hA) = ⋃ p, A p := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨v, x, rfl⟩ := exists_colimι _ z
    exact Set.mem_iUnion.mpr ⟨_, x.2⟩
  · intro h
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp h
    exact ⟨colimι (subspaceDiagram hA).toTrisp (vertexOf (A := ofPoset P) p) ⟨x, hp⟩, rfl⟩

/-- The map of the colimit to the space is injective if any two members of the family that contain a
point `x` contain a third member with this property. -/
theorem injective_subspaceColimMap
    (hd : ∀ x p q, x ∈ A p → x ∈ A q → ∃ r, p ≤ r ∧ q ≤ r ∧ x ∈ A r) :
    Function.Injective (subspaceColimMap hA) := by
  intro z z' h
  obtain ⟨v, x, rfl⟩ := exists_colimι _ z
  obtain ⟨w, y, rfl⟩ := exists_colimι _ z'
  obtain ⟨p, rfl⟩ := (vertexEquiv (A := ofPoset P)).surjective v
  obtain ⟨q, rfl⟩ := (vertexEquiv (A := ofPoset P)).surjective w
  change A p at x
  change A q at y
  have h : x.1 = y.1 := h
  obtain ⟨r, hp, hq, hr⟩ := hd x.1 p q x.2 (h ▸ y.2)
  refine (colimι_eq_of_le hA hp ⟨x.1, hr⟩).symm.trans ?_
  refine (colimι_eq_of_le hA hq ⟨x.1, hr⟩).trans ?_
  exact congrArg _ (Subtype.ext h)

/-- **The colimit of a diagram of subspaces.** Let the sets `A p` cover `X`, and let any two of them
that contain a point `x` contain a third one with this property. Then the map of the colimit to `X`
is a continuous bijection. It is a homeomorphism if and only if the topology of `X` is coherent with
the family: a set is open if its intersections with the sets `A p` are open in them. -/
theorem isHomeomorph_subspaceColimMap_iff (hc : ⋃ p, A p = Set.univ)
    (hd : ∀ x p q, x ∈ A p → x ∈ A q → ∃ r, p ≤ r ∧ q ≤ r ∧ x ∈ A r) :
    IsHomeomorph (subspaceColimMap hA) ↔ IsCoherentWith (Set.range A) := by
  have hb : Function.Bijective (subspaceColimMap hA) :=
    ⟨injective_subspaceColimMap hA hd,
      Set.range_eq_univ.mp ((range_subspaceColimMap hA).trans hc)⟩
  have hq : ∀ U : Set X, IsOpen (subspaceColimMap hA ⁻¹' U) ↔
      ∀ p, IsOpen (Subtype.val ⁻¹' U : Set (A p)) := by
    intro U
    rw [← (isQuotientMap_colimι (subspaceDiagram hA).toTrisp).isOpen_preimage, isOpen_sigma_iff,
      ← (vertexEquiv (A := ofPoset P)).forall_congr_right]
    rfl
  constructor
  · intro h
    refine ⟨fun U hU => ?_⟩
    have := (hq U).mpr fun p => hU _ ⟨p, rfl⟩
    rwa [h.isQuotientMap.isOpen_preimage] at this
  · intro h
    refine ⟨(subspaceColimMap hA).hom.continuous, fun U hU => ?_, hb⟩
    refine h.isOpen_of_forall_induced _ ?_
    rintro _ ⟨p, rfl⟩
    refine (hq _).mp ?_ p
    rwa [Set.preimage_image_eq _ hb.1]

/-! ### The points of the homotopy colimit -/

/-- The vertices of a simplex of the order complex, in decreasing order. -/
def chainObj {n : ℕ} (s : (ofPoset P).nerve.Simplex n) : Fin (n + 1) → P := Chain.obj s

/-- The point of the order complex with barycentric coordinates `t` in the simplex `s`. -/
def chainPoint {n : ℕ} (s : (ofPoset P).nerve.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    (orderComplex P).Realization :=
  realizationMk (t.map (chainObj s)).weights (t.map (chainObj s)).weights.support
    (mem_orderComplex_iff.mpr ⟨(t.map (chainObj s)).support_weights_nonempty, by
      classical
      have h : ∀ p ∈ (t.map (chainObj s)).weights.support, ∃ i, chainObj s i = p := fun p hp => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
        exact ⟨i, hi⟩
      intro p hp q hq _
      obtain ⟨i, rfl⟩ := h p hp
      obtain ⟨j, rfl⟩ := h q hq
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact .inr (Chain.hom s i j hij).down.down.le
      · exact .inl le_rfl
      · exact .inl (Chain.hom s j i hij).down.down.le⟩)
    (fun _ => StdSimplex.weights_nonneg _) (t.map (chainObj s)).total subset_rfl

theorem chainPoint_val {n : ℕ} (s : (ofPoset P).nerve.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    (chainPoint s t).1 = (t.map (chainObj s)).weights := rfl

theorem chainObj_injective {n : ℕ} (s : (ofPoset P).nerve.Simplex n) :
    Function.Injective (chainObj s) :=
  OrderDual.toDual.injective.comp ((posetChainEquiv n s).2.injective)

theorem chainPoint_val_obj {n : ℕ} (s : (ofPoset P).nerve.Simplex n)
    (t : StdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    (chainPoint s t).1 (chainObj s i) = t.weights i :=
  Finsupp.mapDomain_apply_of_injective (chainObj_injective s) _ _

theorem continuous_chainPoint {n : ℕ} (s : (ofPoset P).nerve.Simplex n) :
    Continuous (chainPoint s) := by
  classical
  refine continuous_realization_of_support_subset (Finset.univ.image (chainObj s))
    (fun t p hp => ?_) fun p => ?_
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  · exact (StdSimplex.continuous_weights_apply ℝ p).comp (StdSimplex.continuous_map ℝ (chainObj s))

theorem chainPoint_map {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (s : (ofPoset P).nerve.Simplex n)
    (t : StdSimplex ℝ (Fin (m + 1))) :
    chainPoint ((ofPoset P).nerve.map f.op s : (ofPoset P).nerve.Simplex m) t =
      chainPoint s (t.map (operator f).toOrderHom) :=
  Subtype.ext (congrArg StdSimplex.weights
    (StdSimplex.map_map t (operator f).toOrderHom (chainObj s)).symm)

theorem chainPoint_coface {n : ℕ} (i : Fin (n + 2)) (s : (ofPoset P).nerve.Simplex (n + 1))
    (t : StdSimplex ℝ (Fin (n + 1))) :
    chainPoint ((ofPoset P).nerve.map (coface i).op s : (ofPoset P).nerve.Simplex n) t =
      chainPoint s (t.map i.succAbove) :=
  (chainPoint_map (coface i) s t).trans (by rw [operator_coface]; rfl)

/-- **The projection of the homotopy colimit of a diagram of subspaces to the order complex.** -/
def subspaceBase : C(hocolim (subspaceDiagram hA).toTrisp, (orderComplex P).Realization) :=
  hocolimDesc (fun s => ⟨fun p => chainPoint s p.1, (continuous_chainPoint s).comp continuous_fst⟩)
    (fun i s t _ => chainPoint_coface i.succ s t) (fun s t _ => chainPoint_coface 0 s t)

/-- **The projection of the homotopy colimit of a diagram of subspaces to the space.** -/
def subspaceProj : C(hocolim (subspaceDiagram hA).toTrisp, X) :=
  (subspaceColimMap hA).hom.comp (fiberProjection (subspaceDiagram hA).toTrisp).hom

theorem subspaceBase_hocolimPoint {n : ℕ} (s : (ofPoset P).nerve.Simplex n)
    (t : StdSimplex ℝ (Fin (n + 1)))
    (x : (subspaceDiagram hA).toTrisp.obj (vertex s 0)) :
    subspaceBase hA (hocolimPoint (subspaceDiagram hA).toTrisp s t x) = chainPoint s t :=
  hocolimDesc_hocolimPoint (D := (subspaceDiagram hA).toTrisp)
    (fun s => ⟨fun p => chainPoint s p.1, (continuous_chainPoint s).comp continuous_fst⟩)
    (fun i s t _ => chainPoint_coface i.succ s t) (fun s t _ => chainPoint_coface 0 s t) s t x

theorem subspaceProj_hocolimPoint {n : ℕ} (s : (ofPoset P).nerve.Simplex n)
    (t : StdSimplex ℝ (Fin (n + 1)))
    (x : (subspaceDiagram hA).toTrisp.obj (vertex s 0)) :
    subspaceProj hA (hocolimPoint (subspaceDiagram hA).toTrisp s t x) = subspaceDiagramVal x :=
  congrArg (subspaceColimMap hA) (fiberProjection_hocolimPoint _ s t x)

variable {hA} in
theorem exists_isInterior_hocolimPoint (z : hocolim (subspaceDiagram hA).toTrisp) :
    ∃ (n : ℕ) (s : (ofPoset P).nerve.Simplex n) (t : _) (x : _), IsInterior t ∧
      hocolimPoint (subspaceDiagram hA).toTrisp s t x = z := by
  obtain ⟨n, ⟨s, x⟩, t, ht, h⟩ := FatRealization.exists_isInterior_point
    (X := (subspaceDiagram hA).toTrisp.total) z
  exact ⟨n, s, t, x, ht, h⟩

theorem support_chainPoint {n : ℕ} (s : (ofPoset P).nerve.Simplex n)
    {t : StdSimplex ℝ (Fin (n + 1))} (ht : IsInterior t) :
    ((chainPoint s t).1.support : Set P) = Set.range (chainObj s) := by
  classical
  ext p
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  constructor
  · intro hp
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hp))
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    rw [chainPoint_val_obj]
    exact (ht i).ne'

variable {hA} in
/-- A point of the homotopy colimit lies over points of the members of the family that belong to the
simplex of its projection to the order complex. -/
theorem subspaceProj_mem (z : hocolim (subspaceDiagram hA).toTrisp) {p : P}
    (hp : p ∈ (subspaceBase hA z).1.support) : subspaceProj hA z ∈ A p := by
  obtain ⟨n, s, t, x, ht, rfl⟩ := exists_isInterior_hocolimPoint z
  rw [subspaceBase_hocolimPoint, ← Finset.mem_coe, support_chainPoint s ht] at hp
  obtain ⟨i, rfl⟩ := hp
  rw [subspaceProj_hocolimPoint]
  have hx : subspaceDiagramVal x ∈ A (chainObj s 0) := by
    rw [chainObj, ← nerve_vertex_obj (A := ofPoset P) s 0 0]
    exact subspaceDiagramVal_mem x
  obtain rfl | hi := (Fin.zero_le i).eq_or_lt
  · exact hx
  · exact hA (Chain.hom s 0 i hi).down.down.le hx

variable {hA} in
/-- **A point of the homotopy colimit of a diagram of subspaces is determined by its projections**
to the order complex and to the space. -/
theorem subspaceHocolim_ext {z z' : hocolim (subspaceDiagram hA).toTrisp}
    (h₁ : subspaceBase hA z = subspaceBase hA z') (h₂ : subspaceProj hA z = subspaceProj hA z') :
    z = z' := by
  obtain ⟨n, s, t, x, ht, rfl⟩ := exists_isInterior_hocolimPoint z
  obtain ⟨m, s', t', x', ht', rfl⟩ := exists_isInterior_hocolimPoint z'
  rw [subspaceBase_hocolimPoint, subspaceBase_hocolimPoint] at h₁
  rw [subspaceProj_hocolimPoint, subspaceProj_hocolimPoint] at h₂
  have hr : Set.range (chainObj s) = Set.range (chainObj s') := by
    rw [← support_chainPoint s ht, ← support_chainPoint s' ht', h₁]
  obtain rfl : n = m := by
    have := congrArg Nat.card (congrArg Set.Elem hr)
    rw [Nat.card_range_of_injective (chainObj_injective s),
      Nat.card_range_of_injective (chainObj_injective s')] at this
    simpa using this
  obtain rfl : s = s' := by
    refine (posetChainEquiv n).injective (Subtype.ext ?_)
    exact (StrictMono.range_inj_of_wellFoundedLT (posetChainEquiv n s).2
      (posetChainEquiv n s').2).mp hr
  obtain rfl : t = t' := by
    refine StdSimplex.ext (Finsupp.ext fun i => ?_)
    rw [← chainPoint_val_obj s t, h₁, chainPoint_val_obj]
  obtain rfl : x = x' := subspaceDiagramVal_injective h₂
  rfl

/-- Every nonempty finite chain is the set of vertices of a simplex of the order complex. -/
theorem exists_range_chainObj {c : Finset P} (hc : c ∈ orderComplex P) :
    ∃ (n : ℕ) (s : (ofPoset P).nerve.Simplex n), Set.range (chainObj s) = c := by
  classical
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff.mp hc
  let _ : LinearOrder {p // p ∈ c} :=
    { (inferInstance : PartialOrder {p // p ∈ c}) with
      le_total := fun a b => hch.total a.2 b.2
      toDecidableLE := Classical.decRel _ }
  have hcard : Fintype.card {p // p ∈ c}ᵒᵈ = (c.card - 1) + 1 := by
    have := hne.card_pos
    change Fintype.card {p // p ∈ c} = _
    rw [Fintype.card_coe]
    omega
  let e := Fintype.orderIsoFinOfCardEq {p // p ∈ c}ᵒᵈ hcard
  let v : Fin (c.card - 1 + 1) → Pᵒᵈ := fun i => OrderDual.toDual (OrderDual.ofDual (e i)).1
  have hv : StrictMono v := fun i j h => e.strictMono h
  refine ⟨c.card - 1, (posetChainEquiv _).symm ⟨v, hv⟩, ?_⟩
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact (OrderDual.ofDual (e i)).2
  · intro hp
    refine ⟨e.symm (OrderDual.toDual ⟨p, hp⟩), ?_⟩
    change (OrderDual.ofDual (e (e.symm _))).1 = p
    rw [OrderIso.apply_symm_apply]
    rfl

/-- A point of the order complex whose support lies in a simplex, in terms of the simplex. -/
theorem exists_chainPoint_eq {n : ℕ} (s : (ofPoset P).nerve.Simplex n)
    (a : (orderComplex P).Realization) (h : (a.1.support : Set P) ⊆ Set.range (chainObj s)) :
    ∃ t, chainPoint s t = a := by
  let w : StdSimplex ℝ P := ⟨a.1, Realization.nonneg _ a, Realization.sum_eq_one _ a⟩
  obtain ⟨t, ht⟩ := (StdSimplex.mem_range_map_iff (chainObj s) w).mpr fun p hp => by
    by_contra h0
    exact hp (h (Finsupp.mem_support_iff.mpr h0))
  exact ⟨t, Subtype.ext (congrArg StdSimplex.weights ht)⟩

variable {hA} in
/-- The point of the homotopy colimit given by a point of a simplex and a point of the space at its
first vertex. -/
def subspacePoint {n : ℕ} (s : (ofPoset P).nerve.Simplex n) (t : StdSimplex ℝ (Fin (n + 1)))
    (x : A (chainObj s 0)) : hocolim (subspaceDiagram hA).toTrisp :=
  hocolimPoint (subspaceDiagram hA).toTrisp s t
    (⟨x.1, (nerve_vertex_obj (A := ofPoset P) s 0 0).symm ▸ x.2⟩ :
      A (Chain.obj (vertex (S := (ofPoset P).nerve) s 0) 0))

theorem subspaceBase_subspacePoint {n : ℕ} (s : (ofPoset P).nerve.Simplex n)
    (t : StdSimplex ℝ (Fin (n + 1))) (x : A (chainObj s 0)) :
    subspaceBase hA (subspacePoint s t x) = chainPoint s t :=
  subspaceBase_hocolimPoint hA s t _

theorem subspaceProj_subspacePoint {n : ℕ} (s : (ofPoset P).nerve.Simplex n)
    (t : StdSimplex ℝ (Fin (n + 1))) (x : A (chainObj s 0)) :
    subspaceProj hA (subspacePoint s t x) = x.1 :=
  subspaceProj_hocolimPoint hA s t _

variable {hA} in
theorem continuous_subspacePoint {n : ℕ} (s : (ofPoset P).nerve.Simplex n) :
    Continuous fun p : StdSimplex ℝ (Fin (n + 1)) × A (chainObj s 0) =>
      (subspacePoint s p.1 p.2 : hocolim (subspaceDiagram hA).toTrisp) :=
  (continuous_hocolimPoint (subspaceDiagram hA).toTrisp s).comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))

/-- **The points of the homotopy colimit of a diagram of subspaces** are the pairs of a point `a` of
the order complex and a point `x` of the space that lies in `A p` for every vertex `p` of the
simplex that contains `a` in its interior. -/
theorem exists_subspaceHocolim (a : (orderComplex P).Realization) (x : X)
    (hx : ∀ p ∈ a.1.support, x ∈ A p) : ∃ z : hocolim (subspaceDiagram hA).toTrisp,
      subspaceBase hA z = a ∧ subspaceProj hA z = x := by
  obtain ⟨n, s, hs⟩ := exists_range_chainObj ((orderComplex P).support_mem a)
  obtain ⟨t, ht⟩ := exists_chainPoint_eq s a hs.superset
  have h0 : x ∈ A (chainObj s 0) := hx _ (Finset.mem_coe.mp (hs.subset ⟨0, rfl⟩))
  exact ⟨subspacePoint s t ⟨x, h0⟩, (subspaceBase_subspacePoint hA s t _).trans ht,
    subspaceProj_subspacePoint hA s t _⟩

variable {hA} in
/-- **Continuity into the homotopy colimit of a diagram of subspaces.** A map `F` into the homotopy
colimit is continuous if its projection to `X` and the barycentric coordinates of its projection to
the order complex are continuous, and if every point has a neighbourhood `W` and a finite set `Q` of
elements of `P` such that the projections of the points of `F(W)` to the order complex are supported
on `Q` and those to `X` lie in `A p` for all `p ∈ Q`. -/
theorem continuous_subspaceHocolim {Z : Type*} [TopologicalSpace Z]
    {F : Z → hocolim (subspaceDiagram hA).toTrisp}
    (hp : Continuous fun z => subspaceProj hA (F z))
    (hb : ∀ p, Continuous fun z => (subspaceBase hA (F z)).1 p)
    (hloc : ∀ z, ∃ Q : Finset P, ∀ᶠ y in 𝓝 z, (subspaceBase hA (F y)).1.support ⊆ Q ∧
      ∀ p ∈ Q, subspaceProj hA (F y) ∈ A p) : Continuous F := by
  classical
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨Q, hQ⟩ := hloc z
  let W : Set Z :=
    {y | (subspaceBase hA (F y)).1.support ⊆ Q ∧ ∀ p ∈ Q, subspaceProj hA (F y) ∈ A p}
  let C : Finset P → Set Z := fun c => {y | (subspaceBase hA (F y)).1.support ⊆ c}
  have hC : ∀ c, IsClosed (C c) := fun c => by
    have : C c = ⋂ p ∈ (cᶜ : Set P), {y | (subspaceBase hA (F y)).1 p = 0} := by
      ext y
      simp only [C, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_coe]
      exact ⟨fun h p hp => by_contra fun h0 => hp (h (Finsupp.mem_support_iff.mpr h0)),
        fun h p hp => by_contra fun h0 => Finsupp.mem_support_iff.mp hp (h p h0)⟩
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (hb p) continuous_const
  have key : ∀ c ∈ Q.powerset.filter (· ∈ orderComplex P), ContinuousWithinAt F (C c ∩ W) z := by
    intro c hc
    obtain ⟨hcQ, hc⟩ := Finset.mem_filter.mp hc
    rw [Finset.mem_powerset] at hcQ
    by_cases hz : z ∈ C c ∩ W
    swap
    · by_cases hz' : z ∈ C c
      · exact absurd ⟨hz', mem_of_mem_nhds hQ⟩ hz
      · exact (continuousWithinAt_of_notMem_closure (by rwa [(hC c).closure_eq])).mono
          Set.inter_subset_left
    have hcont : ContinuousOn F (C c ∩ W) := by
      obtain ⟨n, s, hs⟩ := exists_range_chainObj hc
      have hy : ∀ y : ↥(C c ∩ W), ∃ t, chainPoint s t = subspaceBase hA (F y) := fun y =>
        exists_chainPoint_eq s _ (by rw [hs]; exact_mod_cast y.2.1)
      choose t ht using hy
      have h0 : ∀ y : ↥(C c ∩ W), subspaceProj hA (F y) ∈ A (chainObj s 0) := fun y =>
        y.2.2.2 _ (hcQ (Finset.mem_coe.mp (hs.subset ⟨0, rfl⟩)))
      have htc : Continuous t := by
        rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff, continuous_pi_iff]
        intro i
        have : (fun y => (t y).weights i) = fun y : ↥(C c ∩ W) =>
            (subspaceBase hA (F y)).1 (chainObj s i) := by
          funext y
          rw [← ht, chainPoint_val_obj]
        exact this ▸ (hb _).comp continuous_subtype_val
      rw [continuousOn_iff_continuous_domRestrict]
      have : (C c ∩ W).domRestrict F = fun y => subspacePoint s (t y) ⟨_, h0 y⟩ := by
        funext y
        refine subspaceHocolim_ext ?_ ?_
        · rw [subspaceBase_subspacePoint, ht]
          rfl
        · rw [subspaceProj_subspacePoint]
          rfl
      rw [this]
      exact (continuous_subspacePoint s).comp
        (htc.prodMk ((hp.comp continuous_subtype_val).subtype_mk _))
    exact hcont z hz
  have hU : ContinuousWithinAt F
      (⋃ c ∈ (Q.powerset.filter (· ∈ orderComplex P) : Set (Finset P)), C c ∩ W) z := by
    rw [ContinuousWithinAt, nhdsWithin_biUnion (Finset.finite_toSet _)]
    exact tendsto_iSup.mpr fun c => tendsto_iSup.mpr fun hc => key c (Finset.mem_coe.mp hc)
  refine hU.continuousAt (mem_of_superset hQ fun y hy => ?_)
  refine Set.mem_iUnion₂.mpr ⟨(subspaceBase hA (F y)).1.support, ?_, Finset.Subset.refl _, hy⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hy.1, (orderComplex P).support_mem _⟩

end TopComb
