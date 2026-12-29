module

public import TopComb.StellarMoves.FlagComplexes
public import TopComb.StellarMoves.ManifoldMoves
public import TopComb.StellarMoves.PLManifold
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarGluing
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ManifoldSimplex

/-!
# The space of flag spheres

An edge `ab` of a complex is contracted by moving `a` to `b`. The contraction is admissible if `ab`
is contained in no induced cycle of length four of the graph of the complex. This file shows that
subdivisions of edges and admissible contractions lead from the boundary of the cross-polytope to
all piecewise linear spheres that are flag complexes, and to no other complexes.

* `TopComb.StellarMoves.IsAdmissibleContraction.isFlag`: admissible contractions preserve flag
  complexes.
* `TopComb.StellarMoves.isCombinatorialSphere_map_contractTo`: the contraction of an edge of a flag
  sphere gives a sphere. The deletion of `a` is a ball, and its boundary is the link of `a`. The
  contraction replaces the star of `a` by the cone with apex `b` over the deletion of `b` in this
  link, which is a ball with the same boundary.
* `TopComb.StellarMoves.IsEdgeSubdivision.isAdmissibleContraction`: the inverse of the subdivision
  of an edge of a flag complex is an admissible contraction.
* `TopComb.StellarMoves.octahedralSphere`: the boundary of the cross-polytope as a complex on `ℕ`.
* `TopComb.StellarMoves.isFlag_and_isCombinatorialSphere_iff_reflTransGen`: **a complex is a flag
  sphere of dimension `n` if and only if it can be reached from the octahedral sphere of dimension
  `n` by subdivisions of edges and admissible contractions**.

## References

* F. H. Lutz, E. Nevo, *Stellar theory for flag complexes*, arXiv:1302.5197.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex

namespace TopComb.StellarMoves

section Contraction

variable {ι : Type*} [DecidableEq ι] {K L : PreAbstractSimplicialComplex ι} {a b : ι}

/-- The map that moves the vertex `a` to `b` and fixes all other vertices. -/
def contractTo (a b : ι) (x : ι) : ι := if x = a then b else x

theorem image_contractTo_of_notMem {σ : Finset ι} (h : a ∉ σ) : σ.image (contractTo a b) = σ := by
  conv_rhs => rw [← Finset.image_id (s := σ)]
  exact Finset.image_congr fun x hx => ite_eq_right fun e : x = a => h (e ▸ hx)

theorem image_contractTo_insert {σ : Finset ι} (h : a ∉ σ) :
    (insert a σ).image (contractTo a b) = insert b σ := by
  rw [Finset.image_insert, image_contractTo_of_notMem h, contractTo, ite_eq_left rfl]

/-- The faces of the complex after the contraction of `a` to `b`: the faces of `K` without `a`, and
the sets `σ` with `b ∈ σ` for which `b` can be replaced by `a`. -/
theorem mem_map_contractTo {σ : Finset ι} (hab : a ≠ b) :
    σ ∈ K.map (contractTo a b) ↔ a ∉ σ ∧ (σ ∈ K ∨ b ∈ σ ∧ insert a (σ.erase b) ∈ K) := by
  rw [mem_map_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    by_cases ha : a ∈ τ
    · obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ, a ∉ ρ ∧ insert a ρ = τ :=
        ⟨τ.erase a, notMem_erase _ _, insert_erase ha⟩
      rw [image_contractTo_insert hρ]
      refine ⟨by simp [hab, hρ], .inr ⟨mem_insert_self _ _, ?_⟩⟩
      refine (K.isRelLowerSet_faces hτ).2 (insert_subset_insert _ ?_) (insert_nonempty _ _)
      rw [erase_insert_eq_erase]
      exact erase_subset _ _
    · rw [image_contractTo_of_notMem ha]
      exact ⟨ha, .inl hτ⟩
  · rintro ⟨ha, h | ⟨hb, h⟩⟩
    · exact ⟨σ, h, image_contractTo_of_notMem ha⟩
    · refine ⟨_, h, ?_⟩
      rw [image_contractTo_insert fun h => ha (mem_of_mem_erase h), insert_erase hb]

/-- The edge `{a, b}` is contained in no induced cycle of length four. -/
def NoInducedSquare (K : PreAbstractSimplicialComplex ι) (a b : ι) : Prop :=
  ∀ x y, x ≠ b → y ≠ a → x ≠ y → {a, x} ∈ K → {b, y} ∈ K → {x, y} ∈ K → {a, y} ∈ K ∨ {b, x} ∈ K

/-- The complex `L` arises from `K` by an **admissible contraction**: the contraction of an edge
`{a, b}` that is contained in no induced cycle of length four. The vertex that arises is called
`b`. -/
def IsAdmissibleContraction (K L : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ a b, a ≠ b ∧ {a, b} ∈ K ∧ NoInducedSquare K a b ∧ L = K.map (contractTo a b)

/-- In a flag complex a nonempty set whose pairs are faces is a face. -/
theorem mem_of_forall_pair_mem (hK : K.IsFlag) {σ : Finset ι}
    (hσ : σ.Nonempty) (h : ∀ x ∈ σ, ∀ y ∈ σ, {x, y} ∈ K) : σ ∈ K := by
  refine isFlag_iff.1 hK hσ fun τ hτ hτσ hc => ?_
  rcases hc.lt_or_eq with hc | hc
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (by omega) hτ.card_pos)
    have hx := hτσ (mem_singleton_self x)
    simpa using h x hx x hx
  · obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.1 hc
    exact h x (hτσ (by simp)) y (hτσ (by simp))

/-- **Admissible contractions preserve flag complexes.** This is a part of Corollary 6.2 of F. H.
Lutz, E. Nevo, *Stellar theory for flag complexes*, arXiv:1302.5197. -/
theorem IsAdmissibleContraction.isFlag (h : IsAdmissibleContraction K L) (hK : K.IsFlag) :
    L.IsFlag := by
  obtain ⟨a, b, hab, habK, hsq, rfl⟩ := h
  rw [isFlag_iff]
  intro σ hσ h
  have h2 : ∀ x ∈ σ, ∀ y ∈ σ, {x, y} ∈ K.map (contractTo a b) := fun x hx y hy =>
    h (insert_nonempty _ _) (insert_subset hx (singleton_subset_iff.2 hy)) card_le_two
  simp only [mem_map_contractTo hab] at h2
  have haσ : a ∉ σ := fun ha => (h2 a ha a ha).1 (by simp)
  have h3 : ∀ x ∈ σ, x ≠ b → ∀ y ∈ σ, y ≠ b → {x, y} ∈ K := fun x hx hxb y hy hyb =>
    (h2 x hx y hy).2.resolve_right fun h => by simp [hxb.symm, hyb.symm] at h
  change σ ∈ K.map (contractTo a b)
  rw [mem_map_contractTo hab]
  refine ⟨haσ, ?_⟩
  by_cases hbσ : b ∈ σ
  swap
  · exact .inl (mem_of_forall_pair_mem hK hσ fun x hx y hy =>
      h3 x hx (fun e => hbσ (e ▸ hx)) y hy fun e => hbσ (e ▸ hy))
  have hb : ({b} : Finset ι) ∈ K := mem_of_subset habK (by simp) (singleton_nonempty b)
  have ha : ({a} : Finset ι) ∈ K := mem_of_subset habK (by simp) (singleton_nonempty a)
  have h4 : ∀ y ∈ σ, y ≠ b → {b, y} ∈ K ∨ {a, y} ∈ K := fun y hy hyb => by
    refine (h2 b hbσ y hy).2.imp_right fun h => ?_
    rw [erase_insert (by simpa using hyb.symm)] at h
    exact h.2
  by_cases h5 : ∀ y ∈ σ, y ≠ b → {b, y} ∈ K
  · refine .inl (mem_of_forall_pair_mem hK hσ fun x hx y hy => ?_)
    by_cases hxb : x = b <;> by_cases hyb : y = b
    · subst hxb; subst hyb; simpa using hb
    · subst hxb; exact h5 y hy hyb
    · subst hyb; rw [pair_comm]; exact h5 x hx hxb
    · exact h3 x hx hxb y hy hyb
  push Not at h5
  obtain ⟨x, hx, hxb, hxb'⟩ := h5
  have hxa := (h4 x hx hxb).resolve_left hxb'
  have h6 : ∀ y ∈ σ, y ≠ b → {a, y} ∈ K := by
    intro y hy hyb
    by_contra hya
    have hyb' := (h4 y hy hyb).resolve_right hya
    rcases hsq x y hxb (fun e => haσ (e ▸ hy)) (fun e => hya (e ▸ hxa)) hxa hyb'
      (h3 x hx hxb y hy hyb) with h | h
    exacts [hya h, hxb' h]
  refine .inr ⟨hbσ, mem_of_forall_pair_mem hK (insert_nonempty _ _) fun x hx y hy => ?_⟩
  rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
  · simpa using ha
  · exact h6 y (mem_of_mem_erase hy') (ne_of_mem_erase hy')
  · rw [pair_comm]
    exact h6 x (mem_of_mem_erase hx') (ne_of_mem_erase hx')
  · exact h3 x (mem_of_mem_erase hx') (ne_of_mem_erase hx') y (mem_of_mem_erase hy')
      (ne_of_mem_erase hy')

/-- A sphere with a chosen vertex. -/
theorem isConedManifold_of_isCombinatorialSphere {n : ℕ} (hS : IsCombinatorialSphere K (n + 1))
    (ha : ({a} : Finset ι) ∈ K) : IsConedManifold K a (n + 1) :=
  ⟨hS.finite_faces, ha, fun _ _ hw => .inr ⟨n, rfl, hS.isCombinatorialSphere_link_singleton hw⟩⟩

/-- The boundary of the ball that remains after the deletion of a vertex of a sphere. -/
theorem pseudomanifoldBoundary_deletion_singleton {n : ℕ} (hS : IsCombinatorialSphere K (n + 1))
    (ha : ({a} : Finset ι) ∈ K) :
    (deletion K {a}).pseudomanifoldBoundary (n + 1) = link K {a} := by
  rw [pseudomanifoldBoundary_eq_manifoldBoundary
    (isCombinatorialBall_deletion_singleton hS ha).isCombinatorialManifold (by omega),
    (isConedManifold_of_isCombinatorialSphere hS ha).manifoldBoundary_deletion]

private theorem mem_cone {M : PreAbstractSimplicialComplex ι} (hb : ({b} : Finset ι) ∉ M)
    {σ : Finset ι} : σ ∈ disjJoin (point b) M ↔ (b ∉ σ ∧ σ ∈ M) ∨ σ = {b} ∨
      (b ∈ σ ∧ σ.erase b ∈ M) := by
  have hbM : ∀ {τ}, τ ∈ M → b ∉ τ := fun h => notMem_of_singleton_notMem hb h
  rw [mem_disjJoin_iff]
  constructor
  · rintro (h | h | ⟨α, hα, β, hβ, rfl⟩)
    · exact .inr (.inl (mem_point.1 h))
    · exact .inl ⟨hbM h, h⟩
    · rw [mem_point.1 hα, ← insert_eq]
      exact .inr (.inr ⟨mem_insert_self _ _, by rwa [erase_insert (hbM hβ)]⟩)
  · rintro (h | h | ⟨h, h'⟩)
    · exact .inr (.inl h.2)
    · exact .inl (mem_point.2 h)
    · exact .inr (.inr ⟨{b}, mem_point.2 rfl, _, h', by rw [← insert_eq, insert_erase h]⟩)

private theorem mem_link_single {σ : Finset ι} :
    σ ∈ link K {a} ↔ σ.Nonempty ∧ a ∉ σ ∧ insert a σ ∈ K := by
  rw [mem_link_nonempty, disjoint_singleton_right, Finset.union_comm, ← insert_eq]

/-- **Contractions of flag spheres.** The contraction of an edge of a combinatorial sphere that is a
flag complex gives a combinatorial sphere of the same dimension. -/
theorem isCombinatorialSphere_map_contractTo {n : ℕ} (hS : IsCombinatorialSphere K n)
    (hK : K.IsFlag) (hab : a ≠ b) (habK : {a, b} ∈ K) :
    IsCombinatorialSphere (K.map (contractTo a b)) n := by
  have ha : ({a} : Finset ι) ∈ K := mem_of_subset habK (by simp) (singleton_nonempty a)
  have hb : ({b} : Finset ι) ∈ K := mem_of_subset habK (by simp) (singleton_nonempty b)
  cases n with
  | zero =>
    obtain ⟨p, q, hpq, rfl⟩ := isCombinatorialSphere_zero_iff.1 hS
    have h1 := card_lt_card (mem_simplexBoundary.1 habK).2
    rw [card_pair hab, card_pair hpq] at h1
    omega
  | succ m =>
    have hL := hS.isCombinatorialSphere_link_singleton ha
    have hbL : ({b} : Finset ι) ∈ link K {a} :=
      mem_link_single.2 ⟨singleton_nonempty b, by simpa using hab, habK⟩
    have hE := isCombinatorialBall_deletion_singleton hL hbL
    have hbE : ({b} : Finset ι) ∉ deletion (link K {a}) {b} := fun h =>
      (mem_deletion_singleton.1 h).2 (mem_singleton_self b)
    have hC := hE.disjJoin_point hbE
    have hD := isCombinatorialBall_deletion_singleton hS ha
    have hDb := pseudomanifoldBoundary_deletion_singleton hS ha
    have hCb : (disjJoin (point b) (deletion (link K {a}) {b})).pseudomanifoldBoundary (m + 1) =
        link K {a} := by
      cases m with
      | zero =>
        obtain ⟨p, q, hpq, e⟩ := isCombinatorialSphere_zero_iff.1 hL
        obtain ⟨c, hbc, e⟩ : ∃ c, b ≠ c ∧ link K {a} = simplexBoundary {b, c} := by
          rw [e, mem_simplexBoundary] at hbL
          rcases mem_insert.1 (hbL.2.subset (mem_singleton_self b)) with rfl | h
          · exact ⟨q, hpq, e⟩
          · obtain rfl := mem_singleton.1 h
            exact ⟨p, hpq.symm, by rw [e, pair_comm]⟩
        have h1 : disjJoin (point b) (deletion (simplexBoundary {b, c}) {b}) =
            PreAbstractSimplicialComplex.simplex {b, c} := by
          rw [deletion_simplexBoundary_singleton (by simp), erase_insert (by simpa using hbc)]
          ext σ
          change σ ∈ disjJoin _ _ ↔ σ ∈ PreAbstractSimplicialComplex.simplex _
          rw [mem_cone (by simp [hbc]), mem_simplex, mem_simplex, mem_simplex]
          constructor
          · rintro (⟨-, h, h'⟩ | rfl | ⟨h, h1, h'⟩)
            · exact ⟨h, h'.trans (by simp)⟩
            · exact ⟨singleton_nonempty b, by simp⟩
            · exact ⟨⟨b, h⟩, by rw [← insert_erase h]; exact insert_subset_insert _ h'⟩
          · rintro ⟨h, h'⟩
            by_cases h1 : b ∈ σ
            · rcases (σ.erase b).eq_empty_or_nonempty with h2 | h2
              · exact .inr (.inl (by rw [← insert_erase h1, h2]; rfl))
              · exact .inr (.inr ⟨h1, h2, subset_insert_iff.1 h'⟩)
            · exact .inl ⟨h1, h, (subset_insert_iff_of_notMem h1).1 h'⟩
        rw [e, h1, pseudomanifoldBoundary_simplex (by omega) (card_pair hbc)]
      | succ m =>
        rw [hE.pseudomanifoldBoundary_disjJoin_point (by omega) hbE,
          pseudomanifoldBoundary_deletion_singleton hL hbL]
        have hbl : ({b} : Finset ι) ∉ link (link K {a}) {b} := fun h =>
          (mem_link_single.1 h).2.1 (mem_singleton_self b)
        ext σ
        change σ ∈ deletion (link K {a}) {b} ⊔ disjJoin (point b) _ ↔ σ ∈ link K {a}
        rw [PreAbstractSimplicialComplex.mem_sup, mem_cone hbl, mem_deletion_singleton]
        constructor
        · rintro (h | ⟨-, h⟩ | rfl | ⟨h, h'⟩)
          · exact h.1
          · exact (mem_link.1 h).1
          · exact hbL
          · have := (mem_link_single.1 h').2.2
            rwa [insert_erase h] at this
        · intro h
          by_cases h1 : b ∈ σ
          · rcases (σ.erase b).eq_empty_or_nonempty with h2 | h2
            · exact .inr (.inr (.inl (by rw [← insert_erase h1, h2]; rfl)))
            · exact .inr (.inr (.inr ⟨h1, mem_link_single.2 ⟨h2, notMem_erase _ _, by
                rwa [insert_erase h1]⟩⟩))
          · exact .inl ⟨h, h1⟩
    have hmem : ∀ σ : Finset ι, σ ∈ disjJoin (point b) (deletion (link K {a}) {b}) ↔
        a ∉ σ ∧ ((b ∉ σ ∧ σ.Nonempty ∧ insert a σ ∈ K) ∨ (b ∈ σ ∧ insert a (σ.erase b) ∈ K)) := by
      intro σ
      rw [mem_cone hbE, mem_deletion_singleton, mem_deletion_singleton, mem_link_single,
        mem_link_single]
      constructor
      · rintro (⟨h, ⟨h1, h2, h3⟩, -⟩ | rfl | ⟨h, ⟨h1, h2, h3⟩, -⟩)
        · exact ⟨h2, .inl ⟨h, h1, h3⟩⟩
        · exact ⟨by simpa using hab, .inr ⟨by simp, by simpa using ha⟩⟩
        · exact ⟨fun h4 => h2 (mem_erase.2 ⟨hab, h4⟩), .inr ⟨h, h3⟩⟩
      · rintro ⟨h, ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩
        · exact .inl ⟨h1, ⟨h2, h, h3⟩, h1⟩
        · rcases (σ.erase b).eq_empty_or_nonempty with h3 | h3
          · exact .inr (.inl (by rw [← insert_erase h1, h3]; rfl))
          · exact .inr (.inr ⟨h1, ⟨h3, fun h4 => h (mem_of_mem_erase h4), h2⟩, notMem_erase _ _⟩)
    have hinf : deletion K {a} ⊓ disjJoin (point b) (deletion (link K {a}) {b}) = link K {a} := by
      ext σ
      change (σ ∈ deletion K {a} ∧ σ ∈ disjJoin _ _) ↔ σ ∈ link K {a}
      rw [hmem, mem_deletion_singleton, mem_link_single]
      constructor
      · rintro ⟨⟨h1, h2⟩, -, ⟨h3, h4, h5⟩ | ⟨h3, h4⟩⟩
        · exact ⟨h4, h2, h5⟩
        · refine ⟨⟨b, h3⟩, h2, ?_⟩
          have key : ∀ x ∈ σ, {a, x} ∈ K := fun x hx => by
            by_cases e : x = b
            · rwa [e]
            · exact mem_of_subset h4 (insert_subset_insert _
                (singleton_subset_iff.2 (mem_erase.2 ⟨e, hx⟩))) (insert_nonempty _ _)
          refine mem_of_forall_pair_mem hK (insert_nonempty _ _) fun x hx y hy => ?_
          rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
          · simpa using ha
          · exact key y hy'
          · rw [pair_comm]; exact key x hx'
          · exact mem_of_subset h1 (insert_subset hx' (singleton_subset_iff.2 hy'))
              (insert_nonempty _ _)
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨mem_of_subset h3 (subset_insert _ _) h1, h2⟩, h2, ?_⟩
        by_cases h4 : b ∈ σ
        · exact .inr ⟨h4, mem_of_subset h3 (insert_subset_insert _ (erase_subset _ _))
            (insert_nonempty _ _)⟩
        · exact .inl ⟨h4, h1, h3⟩
    have hsup : K.map (contractTo a b) =
        deletion K {a} ⊔ disjJoin (point b) (deletion (link K {a}) {b}) := by
      ext σ
      change σ ∈ K.map _ ↔ σ ∈ deletion K {a} ⊔ disjJoin (point b) _
      rw [PreAbstractSimplicialComplex.mem_sup, hmem, mem_deletion_singleton,
        mem_map_contractTo hab]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        exacts [.inl ⟨h2, h1⟩, .inr ⟨h1, .inr h2⟩]
      · rintro (⟨h1, h2⟩ | ⟨h1, ⟨h2, h3, h4⟩ | h2⟩)
        exacts [⟨h2, .inl h1⟩, ⟨h1, .inl (mem_of_subset h4 (subset_insert _ _) h3)⟩,
          ⟨h1, .inr h2⟩]
    rw [hsup]
    exact .of_sup_isCombinatorialBall (by omega) hD hC (hinf.trans hDb.symm) (hinf.trans hCb.symm)

/-- The inverse of the subdivision of an edge of a flag complex is an admissible contraction. -/
theorem IsEdgeSubdivision.isAdmissibleContraction (h : IsEdgeSubdivision K L) (hK : K.IsFlag) :
    IsAdmissibleContraction L K := by
  obtain ⟨p, q, v, hpq, hpqK, hv, rfl⟩ := h
  have hvK : ∀ {σ}, σ ∈ K → v ∉ σ := fun h => notMem_of_singleton_notMem hv h
  have hvp : v ≠ p := fun e => hvK hpqK (by simp [e])
  have hvq : v ≠ q := fun e => hvK hpqK (by simp [e])
  have hp : ({p} : Finset ι) ∈ K := mem_of_subset hpqK (by simp) (singleton_nonempty p)
  have hq : ({q} : Finset ι) ∈ K := mem_of_subset hpqK (by simp) (singleton_nonempty q)
  have hns : ∀ x, ¬ ({p, q} : Finset ι) ⊆ {x} := fun x h => by
    have := card_le_card h
    rw [card_pair hpq, card_singleton] at this
    omega
  have h1 : ∀ x, x ≠ v → ({v, x} ∈ stellarSubdivision K {p, q} v ↔ {x} ∪ {p, q} ∈ K) := by
    intro x hx
    rw [insert_mem_stellarSubdivision_iff (by simpa using hx.symm)]
    exact and_iff_right (hns x)
  have h2 : ∀ x y, x ≠ v → y ≠ v → ({x, y} ∈ stellarSubdivision K {p, q} v ↔
      {x, y} ∈ K ∧ ¬ ({p, q} : Finset ι) ⊆ {x, y}) := by
    intro x y hx hy
    rw [mem_stellarSubdivision_iff_of_notMem (by simp [hx.symm, hy.symm])]
  have hvpL : {v, p} ∈ stellarSubdivision K {p, q} v := by
    rw [h1 p hvp.symm, union_eq_right.2 (by simp)]
    exact hpqK
  refine ⟨v, p, hvp, hvpL, ?_, ?_⟩
  · intro x y hxp hyv hxy hvx hpy hxyL
    by_cases hxv : x = v
    · rw [hxv, pair_comm p v]
      exact .inr hvpL
    by_cases hxq : x = q
    · subst hxq
      rw [h2 _ _ hvp.symm hyv] at hpy
      rw [h2 _ _ hxv hyv] at hxyL
      refine .inl ((h1 y hyv).2 (mem_of_forall_pair_mem hK (by simp) ?_))
      have hy : ({y} : Finset ι) ∈ K := mem_of_subset hpy.1 (by simp) (singleton_nonempty y)
      intro u hu w hw
      simp only [mem_union, mem_insert, mem_singleton] at hu hw
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
      · simpa using hy
      · rw [pair_comm]; exact hpy.1
      · rw [pair_comm]; exact hxyL.1
      · exact hpy.1
      · simpa using hp
      · exact hpqK
      · exact hxyL.1
      · rw [pair_comm]; exact hpqK
      · simpa using hq
    · refine .inr ((h2 _ _ hvp.symm hxv).2 ⟨mem_of_subset ((h1 x hxv).1 hvx) ?_
        (insert_nonempty _ _), fun h => ?_⟩)
      · intro z hz
        simp only [mem_union, mem_insert, mem_singleton] at hz ⊢
        tauto
      · have := h (mem_insert_of_mem (mem_singleton_self q))
        simp [hpq.symm, Ne.symm hxq] at this
  · ext σ
    change σ ∈ K ↔ σ ∈ PreAbstractSimplicialComplex.map _ _
    rw [mem_map_contractTo hvp]
    by_cases hvσ : v ∈ σ
    · exact iff_of_false (fun h => hvK h hvσ) fun h => h.1 hvσ
    rw [mem_stellarSubdivision_iff_of_notMem hvσ, insert_mem_stellarSubdivision_iff
      (fun h => hvσ (mem_of_mem_erase h)), and_iff_right hvσ]
    constructor
    · intro h
      by_cases h3 : ({p, q} : Finset ι) ⊆ σ
      · have hpσ := h3 (mem_insert_self _ _)
        refine .inr ⟨hpσ, fun h4 => notMem_erase _ _ (h4 (mem_insert_self _ _)), ?_⟩
        refine mem_of_subset h (union_subset (erase_subset _ _) h3) (by simp)
      · exact .inl ⟨h, h3⟩
    · rintro (h | ⟨h3, -, h4⟩)
      · exact h.1
      · refine mem_of_subset h4 (fun x hx => ?_) ⟨p, h3⟩
        by_cases e : x = p
        · simp [e]
        · exact mem_union_left _ (mem_erase.2 ⟨e, hx⟩)

end Contraction

/-- The octahedral sphere, which is the boundary of the `d`-dimensional cross-polytope: the vertices
are the numbers less than `2 d`, the pairs of opposite vertices are `2 i` and `2 i + 1`, and a
nonempty set of vertices is a face if it contains no pair of opposite vertices. -/
def octahedralSphere (d : ℕ) : PreAbstractSimplicialComplex ℕ :=
  (SimpleGraph.fromRel fun x y : ℕ => x / 2 ≠ y / 2).supportedCliqueComplex {x | x < 2 * d}

theorem mem_octahedralSphere {d : ℕ} {σ : Finset ℕ} : σ ∈ octahedralSphere d ↔ σ.Nonempty ∧
    (∀ x ∈ σ, x < 2 * d) ∧ ∀ x ∈ σ, ∀ y ∈ σ, x / 2 = y / 2 → x = y := by
  rw [octahedralSphere, SimpleGraph.mem_supportedCliqueComplex_iff]
  refine and_congr_right fun _ => and_congr Iff.rfl
    ⟨fun h x hx y hy e => ?_, fun h x hx y hy e => ?_⟩
  · by_contra hxy
    have := (SimpleGraph.fromRel_adj _ _ _).1 (h hx hy hxy)
    omega
  · exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨e, .inl fun e' => e (h x hx y hy e')⟩

/-- The octahedral sphere is a combinatorial sphere. -/
theorem isCombinatorialSphere_octahedralSphere (n : ℕ) :
    IsCombinatorialSphere (octahedralSphere (n + 1)) n := by
  induction n with
  | zero =>
    refine isCombinatorialSphere_zero_iff.2 ⟨0, 1, by omega, ?_⟩
    ext σ
    change σ ∈ octahedralSphere 1 ↔ σ ∈ simplexBoundary {0, 1}
    rw [mem_octahedralSphere, mem_simplexBoundary]
    refine and_congr_right fun hσ => ⟨fun h => ?_, fun h => ⟨fun x hx => ?_, fun x hx y hy _ => ?_⟩⟩
    · refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun e => ?_⟩
      · have := h.1 x hx
        rw [mem_insert, mem_singleton]
        omega
      · have := h.2 0 (by simp [e]) 1 (by simp [e]) (by omega)
        omega
    · have := h.subset hx
      rw [mem_insert, mem_singleton] at this
      omega
    · have h1 := card_lt_card h
      rw [card_pair (by omega)] at h1
      exact card_le_one.1 (by omega) x hx y hy
  | succ n ih =>
    have h0 : IsCombinatorialSphere (simplexBoundary {2 * n + 2, 2 * n + 3}) 0 :=
      isCombinatorialSphere_zero_iff.2 ⟨_, _, by omega, rfl⟩
    have e : octahedralSphere (n + 1 + 1) =
        disjJoin (octahedralSphere (n + 1)) (simplexBoundary {2 * n + 2, 2 * n + 3}) := by
      ext σ
      change σ ∈ octahedralSphere _ ↔ σ ∈ disjJoin _ _
      have hS : ∀ {τ : Finset ℕ}, τ.Nonempty → (∀ x ∈ τ, 2 * (n + 1) ≤ x ∧ x < 2 * (n + 2)) →
          (∀ x ∈ τ, ∀ y ∈ τ, x / 2 = y / 2 → x = y) →
          τ ∈ simplexBoundary {2 * n + 2, 2 * n + 3} := by
        intro τ hτ h1 h2
        refine mem_simplexBoundary.2
          ⟨hτ, Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun e => ?_⟩⟩
        · have := h1 x hx
          rw [mem_insert, mem_singleton]
          omega
        · have := h2 (2 * n + 2) (by simp [e]) (2 * n + 3) (by simp [e]) (by omega)
          omega
      have hS' : ∀ {τ : Finset ℕ}, τ ∈ simplexBoundary {2 * n + 2, 2 * n + 3} →
          ∃ x, τ = {x} ∧ (x = 2 * n + 2 ∨ x = 2 * n + 3) := by
        intro τ hτ
        obtain ⟨h1, h2⟩ := mem_simplexBoundary.1 hτ
        have h3 := card_lt_card h2
        rw [card_pair (by omega)] at h3
        obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm (by omega) h1.card_pos)
        exact ⟨x, rfl, by simpa using h2.subset (mem_singleton_self x)⟩
      rw [mem_disjJoin_iff]
      constructor
      · intro h
        obtain ⟨h1, h2, h3⟩ := mem_octahedralSphere.1 h
        have hA : ∀ {τ}, τ ⊆ σ → τ.Nonempty → (∀ x ∈ τ, x < 2 * (n + 1)) →
            τ ∈ octahedralSphere (n + 1) := fun h4 h5 h6 =>
          mem_octahedralSphere.2 ⟨h5, h6, fun x hx y hy => h3 x (h4 hx) y (h4 hy)⟩
        have hB : ∀ {τ}, τ ⊆ σ → τ.Nonempty → (∀ x ∈ τ, 2 * (n + 1) ≤ x) →
            τ ∈ simplexBoundary {2 * n + 2, 2 * n + 3} := fun h4 h5 h6 =>
          hS h5 (fun x hx => ⟨h6 x hx, h2 x (h4 hx)⟩) fun x hx y hy => h3 x (h4 hx) y (h4 hy)
        have hu := filter_union_filter_not_eq (fun x => x < 2 * (n + 1)) σ
        rcases (σ.filter fun x => x < 2 * (n + 1)).eq_empty_or_nonempty with h4 | h4
        · refine .inr (.inl (hB subset_rfl h1 fun x hx => ?_))
          exact not_lt.1 fun h5 => notMem_empty x (h4 ▸ mem_filter.2 ⟨hx, h5⟩)
        rcases (σ.filter fun x => ¬ x < 2 * (n + 1)).eq_empty_or_nonempty with h5 | h5
        · refine .inl (hA subset_rfl h1 fun x hx => ?_)
          by_contra h6
          exact notMem_empty x (h5 ▸ mem_filter.2 ⟨hx, h6⟩)
        · exact .inr (.inr ⟨_, hA (filter_subset _ _) h4 fun x hx => (mem_filter.1 hx).2, _,
            hB (filter_subset _ _) h5 fun x hx => not_lt.1 (mem_filter.1 hx).2, hu⟩)
      · rintro (h | h | ⟨α, hα, β, hβ, rfl⟩)
        · obtain ⟨h1, h2, h3⟩ := mem_octahedralSphere.1 h
          exact mem_octahedralSphere.2 ⟨h1, fun x hx => (h2 x hx).trans (by omega), h3⟩
        · obtain ⟨x, rfl, hx⟩ := hS' h
          exact mem_octahedralSphere.2 ⟨singleton_nonempty x, by simp; omega, by simp⟩
        · obtain ⟨h1, h2, h3⟩ := mem_octahedralSphere.1 hα
          obtain ⟨z, rfl, hz⟩ := hS' hβ
          refine mem_octahedralSphere.2 ⟨h1.mono subset_union_left, fun x hx => ?_,
            fun x hx y hy hxy => ?_⟩
          · rcases mem_union.1 hx with hx | hx
            · have := h2 x hx; omega
            · rw [mem_singleton.1 hx]; omega
          · rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
            · exact h3 x hx y hy hxy
            · have := h2 x hx
              rw [mem_singleton] at hy
              omega
            · have := h2 y hy
              rw [mem_singleton] at hx
              omega
            · rw [mem_singleton.1 hx, mem_singleton.1 hy]
    rw [e]
    refine IsCombinatorialSphere.disjJoin_of_inf_eq_bot ?_ ih h0
    ext σ
    refine iff_of_false (fun h => ?_) id
    obtain ⟨⟨x, hx⟩, h1, -⟩ := mem_octahedralSphere.1 (show σ ∈ octahedralSphere _ from h.1)
    have h2 := (mem_simplexBoundary.1 (show σ ∈ simplexBoundary _ from h.2)).2.subset hx
    have := h1 x hx
    rw [mem_insert, mem_singleton] at h2
    omega

/-- The octahedral sphere is a flag complex. -/
theorem isFlag_octahedralSphere (d : ℕ) : (octahedralSphere d).IsFlag :=
  isFlag_supportedCliqueComplex _ _

/-- A step of the search: the subdivision of an edge or an admissible contraction. -/
def IsSearchStep (K L : PreAbstractSimplicialComplex ℕ) : Prop :=
  IsEdgeSubdivision K L ∨ IsAdmissibleContraction K L

/-- Complexes that are connected through flag complexes are connected by steps of the search in both
directions. -/
theorem EdgeConnected.reflTransGen_isSearchStep {K L : PreAbstractSimplicialComplex ℕ}
    (h : EdgeConnected True K L) :
    Relation.ReflTransGen IsSearchStep K L ∧ Relation.ReflTransGen IsSearchStep L K := by
  induction h with
  | rel A B h =>
    exact ⟨.single (.inl h.1), .single (.inr (h.1.isAdmissibleContraction (h.2 trivial).1))⟩
  | refl => exact ⟨.refl, .refl⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₂.2.trans ih₁.2⟩

/-- **The search space of flag spheres.** A complex is a flag complex and a combinatorial sphere of
dimension `n` if and only if it can be reached, up to a relabeling of its vertices, from the
octahedral sphere of dimension `n` by subdivisions of edges and admissible contractions. This is
Corollary 6.2 of F. H. Lutz, E. Nevo, *Stellar theory for flag complexes*, arXiv:1302.5197, where
`n = d - 1`. -/
theorem isFlag_and_isCombinatorialSphere_iff_reflTransGen {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {n : ℕ} :
    K.IsFlag ∧ IsCombinatorialSphere K n ↔
      ∃ f : ι → ℕ, {v | ({v} : Finset ι) ∈ K}.InjOn f ∧
        Relation.ReflTransGen IsSearchStep (octahedralSphere (n + 1)) (K.map f) := by
  have hO := isCombinatorialSphere_octahedralSphere n
  constructor
  · rintro ⟨hK, hS⟩
    have h1 : PLHomeomorphic (octahedralSphere (n + 1)) K :=
      hO.plHomeomorphic_standardSimplexBoundary.trans hS.plHomeomorphic_standardSimplexBoundary.symm
    obtain ⟨f, g, hf, hg, h2⟩ := (sameEdgeType_of_plHomeomorphic hO.finite_faces hS.finite_faces
      h1).2 (isFlag_octahedralSphere _) hK
    obtain ⟨ρ, hρ⟩ := map_eq_map_perm hO.finite_faces hf (g := id) (Set.injOn_id _)
    have h3 := h2.map ρ.injective
    rw [hρ, map_id, PreAbstractSimplicialComplex.map_map] at h3
    exact ⟨ρ ∘ g, ρ.injective.comp_injOn hg, h3.reflTransGen_isSearchStep.1⟩
  · rintro ⟨f, hf, h⟩
    generalize e : K.map f = M at h
    have key : M.IsFlag ∧ IsCombinatorialSphere M n := by
      clear e
      induction h with
      | refl => exact ⟨isFlag_octahedralSphere _, hO⟩
      | tail _ h ih =>
        rcases h with h | h
        · refine ⟨h.isFlag ih.1, ?_⟩
          obtain ⟨a, b, v, -, h1, hv, rfl⟩ := h
          exact ih.2.stellarSubdivision h1 hv
        · refine ⟨h.isFlag ih.1, ?_⟩
          obtain ⟨a, b, hab, h1, -, rfl⟩ := h
          exact isCombinatorialSphere_map_contractTo ih.2 ih.1 hab h1
    have : Nonempty ι := by
      by_contra h1
      rw [not_nonempty_iff] at h1
      refine key.2.ne_bot (e ▸ ?_)
      ext σ
      refine iff_of_false (fun h2 => ?_) id
      obtain ⟨τ, hτ, -⟩ := mem_map_iff.1 (show σ ∈ K.map f from h2)
      exact ((K.isRelLowerSet_faces hτ).1.exists_mem.elim fun x _ => h1.elim x)
    have h1 : M.map (Function.invFunOn f {v | ({v} : Finset ι) ∈ K}) = K := by
      rw [← e, PreAbstractSimplicialComplex.map_map]
      conv_rhs => rw [← map_id (K := K)]
      exact map_congr fun x hx => hf.leftInvOn_invFunOn hx
    have hfin : K.faces.Finite := h1 ▸ finite_faces_map key.2.finite_faces _
    have hg : {v | ({v} : Finset ℕ) ∈ M}.InjOn
        (Function.invFunOn f {v | ({v} : Finset ι) ∈ K}) := by
      rw [← e]
      intro x hx y hy hxy
      obtain ⟨x, hx', rfl⟩ := singleton_mem_map_iff.1 hx
      obtain ⟨y, hy', rfl⟩ := singleton_mem_map_iff.1 hy
      rw [hf.leftInvOn_invFunOn hx', hf.leftInvOn_invFunOn hy'] at hxy
      rw [hxy]
    refine ⟨h1 ▸ isFlag_map hg key.1, (isCombinatorialSphere_iff_of_plHomeomorphic hfin
      key.2.finite_faces ?_).2 key.2⟩
    rw [← e]
    exact (SameEdgeType.of_map (b := False) hfin hf).plHomeomorphic hfin
      (finite_faces_map hfin f)

end TopComb.StellarMoves
