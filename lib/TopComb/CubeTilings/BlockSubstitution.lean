module

public import TopComb.CubeTilings.KellerGraph
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

/-! # Block substitution for the Keller graph

A clique with `2^n` elements in the Keller graph on `{0, 1, 2, 3}^n` is constructed for `n = 10` and
`n = 12` (`exists_isNClique_ten`, `exists_isNClique_twelve`). The construction starts with a small
table of symbols, in which some of the symbols `0` and `1` are marked by a prime. Every symbol is
replaced by all the vectors in a set of blocks. The sets of blocks are chosen such that

* each of them is a clique of the Keller graph,
* the sets of different symbols are disjoint, and
* the blocks of two opposite symbols, for example `0'` and `2`, differ by two modulo four in some
  coordinate.

If in addition any two rows of the table have opposite symbols in one column and different symbols
in another column, then the result is a clique (`isClique_substitution`). The blocks have length
four and are given by the table `blockList`.

The cliques that are constructed are not invariant under any translation except the identity. So
the corresponding tilings have exactly the period lattice `2 ℤ^n`.

## References

* J. C. Lagarias, P. W. Shor, *Keller's cube-tiling conjecture is false in high dimensions*, Bull.
  Amer. Math. Soc. (N.S.) 27 (1992), 279–283, arXiv:math/9210222.
-/

@[expose] public section

namespace TopComb

namespace CubeTilings

open Set

/-! ### The general construction -/

section Substitution

variable {ρ κ σ : Type*} {ν : κ → Type*} {opp : σ → σ → Prop}

/-- The conditions for the sets `B x` of blocks that replace the symbols `x`: each `B x` is a clique
of the Keller graph, different symbols have disjoint sets of blocks, and the blocks of opposite
symbols differ by two modulo four in some coordinate. -/
structure IsBlockFamily {ν : Type*} (opp : σ → σ → Prop) (B : σ → Finset (ν → ZMod 4)) :
    Prop where
  isClique : ∀ x, (kellerGraph ν).IsClique (B x : Set (ν → ZMod 4))
  disjoint : ∀ x y, x ≠ y → Disjoint (B x) (B y)
  adj : ∀ x y, opp x y → ∀ u ∈ B x, ∀ v ∈ B y, (cubeGraph ν).Adj u v

/-- Any two rows of the table `R` have opposite symbols in one column, and they have different
symbols in this column and in another column. -/
def IsSymbolClique (opp : σ → σ → Prop) (R : ρ → κ → σ) : Prop :=
  ∀ i j, i ≠ j → ∃ c c', c ≠ c' ∧ opp (R i c) (R j c) ∧ R i c ≠ R j c ∧ R i c' ≠ R j c'

variable [Fintype ρ] [Fintype κ] [∀ c, Fintype (ν c)]

open Classical in
/-- **Block substitution**: the vectors that arise from a row of the table `R` by the replacement of
every symbol by one of its blocks. -/
noncomputable def substitution (B : ∀ c, σ → Finset (ν c → ZMod 4)) (R : ρ → κ → σ) :
    Finset ((Σ c, ν c) → ZMod 4) :=
  {f | ∃ i, ∀ c, (fun k => f ⟨c, k⟩) ∈ B c (R i c)}

variable {B : ∀ c, σ → Finset (ν c → ZMod 4)} {R : ρ → κ → σ}

theorem mem_substitution {f : (Σ c, ν c) → ZMod 4} :
    f ∈ substitution B R ↔ ∃ i, ∀ c, (fun k => f ⟨c, k⟩) ∈ B c (R i c) := by
  simp [substitution]

/-- **The result of a block substitution is a clique of the Keller graph.** This is the claim in
the proof of Theorem A of arXiv:math/9210222 (J. C. Lagarias, P. W. Shor). -/
theorem isClique_substitution (hB : ∀ c, IsBlockFamily opp (B c)) (hR : IsSymbolClique opp R) :
    (kellerGraph (Σ c, ν c)).IsClique (substitution B R : Set ((Σ c, ν c) → ZMod 4)) := by
  intro f hf g hg hfg
  obtain ⟨i, hi⟩ := mem_substitution.mp hf
  obtain ⟨j, hj⟩ := mem_substitution.mp hg
  by_cases hij : i = j
  · subst hij
    obtain ⟨⟨c, k⟩, hck⟩ := Function.ne_iff.mp hfg
    obtain ⟨⟨l, hl⟩, p, q, hpq, hp, hq⟩ :=
      (hB c).isClique _ (hi c) (hj c) fun h => hck (congrFun h k)
    exact ⟨⟨⟨c, l⟩, hl⟩, ⟨c, p⟩, ⟨c, q⟩,
      fun h => hpq (eq_of_heq (Sigma.mk.inj_iff.mp h).2), hp, hq⟩
  · obtain ⟨c, c', hcc, h1, h2, h3⟩ := hR i j hij
    obtain ⟨l, hl⟩ := (hB c).adj _ _ h1 _ (hi c) _ (hj c)
    have hne (d : κ) (hd : R i d ≠ R j d) : ∃ k, f ⟨d, k⟩ ≠ g ⟨d, k⟩ := by
      by_contra! h
      refine Finset.disjoint_left.mp ((hB d).disjoint _ _ hd) (hi d) ?_
      rw [funext h]
      exact hj d
    obtain ⟨p, hp⟩ := hne c h2
    obtain ⟨q, hq⟩ := hne c' h3
    exact ⟨⟨⟨c, l⟩, hl⟩, ⟨c, p⟩, ⟨c', q⟩, fun h => hcc (Sigma.mk.inj_iff.mp h).1, hp, hq⟩

/-- The number of vectors in a block substitution. -/
theorem card_substitution (hB : ∀ c, IsBlockFamily opp (B c)) (hR : IsSymbolClique opp R) :
    (substitution B R).card = ∑ i, ∏ c, (B c (R i c)).card := by
  classical
  have h : substitution B R = Finset.univ.biUnion fun i =>
      (Fintype.piFinset fun c => B c (R i c)).map
        (Equiv.piCurry fun (_ : κ) _ => ZMod 4).symm.toEmbedding := by
    ext f
    rw [mem_substitution, Finset.mem_biUnion]
    refine exists_congr fun i => ?_
    rw [Finset.mem_map_equiv, Equiv.symm_symm, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and]
    rfl
  rw [h, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ => by rw [Finset.card_map, Fintype.card_piFinset]
  · intro i _ j _ hij
    obtain ⟨c, -, -, -, h2, -⟩ := hR i j hij
    rw [Function.onFun, Finset.disjoint_left]
    intro f hf hg
    rw [Finset.mem_map_equiv, Fintype.mem_piFinset] at hf hg
    exact Finset.disjoint_left.mp ((hB c).disjoint _ _ h2) (hf c) (hg c)

/-- If a block substitution is invariant under the translation by `q`, then for every row `i` there
is a row `j` such that in every column the blocks of the symbol of `i` are translated to blocks of
the symbol of `j`. -/
theorem exists_row_of_translation (hB : ∀ c, IsBlockFamily opp (B c)) (hR : IsSymbolClique opp R)
    (hne : ∀ i c, (B c (R i c)).Nonempty) {q : (Σ c, ν c) → ZMod 4}
    (hq : ∀ f ∈ substitution B R, f + q ∈ substitution B R) (i : ρ) :
    ∃ j, ∀ c, ∀ u ∈ B c (R i c), (fun k => u k + q ⟨c, k⟩) ∈ B c (R j c) := by
  classical
  choose u hu using hne i
  have key (w : ∀ c, ν c → ZMod 4) (hw : ∀ c, w c ∈ B c (R i c)) :
      ∃ j, ∀ c, (fun k => w c k + q ⟨c, k⟩) ∈ B c (R j c) :=
    mem_substitution.mp (hq (fun x => w x.1 x.2) (mem_substitution.mpr ⟨i, hw⟩))
  obtain ⟨j, hj⟩ := key u hu
  refine ⟨j, fun c w hw => ?_⟩
  obtain ⟨j', hj'⟩ := key (Function.update u c w) fun d => by
    by_cases hd : d = c
    · subst hd
      rwa [Function.update_self]
    · rw [Function.update_of_ne hd]
      exact hu d
  -- the two rows agree in all other columns
  have h1 (d : κ) (hd : d ≠ c) : R j d = R j' d := by
    by_contra h2
    have h3 := hj' d
    rw [Function.update_of_ne hd] at h3
    exact Finset.disjoint_left.mp ((hB d).disjoint _ _ h2) (hj d) h3
  have h2 : j = j' := by
    by_contra h3
    obtain ⟨d, d', hdd, -, h4, h5⟩ := hR j j' h3
    by_cases hd : d = c
    · exact h5 (h1 d' fun h => hdd (hd.trans h.symm))
    · exact h4 (h1 d hd)
  have h3 := hj' c
  rw [Function.update_self] at h3
  exact h2 ▸ h3

end Substitution

/-- A clique of the Keller graph that is not invariant under translations can be transported to any
set of coordinates with the same number of elements. -/
theorem exists_isNClique_of_card_eq {ι ι' : Type*} [Fintype ι] [Fintype ι'] {N : ℕ}
    (hc : Fintype.card ι = Fintype.card ι') {S : Finset (ι → ZMod 4)}
    (hS : (kellerGraph ι).IsNClique N S) (hq : ∀ q, (∀ s ∈ S, s + q ∈ S) → q = 0) :
    ∃ S' : Finset (ι' → ZMod 4), (kellerGraph ι').IsNClique N S' ∧
      ∀ q, (∀ s ∈ S', s + q ∈ S') → q = 0 := by
  classical
  let e : ι ≃ ι' := Fintype.equivOfCardEq hc
  let F : (ι → ZMod 4) ≃ (ι' → ZMod 4) := e.arrowCongr (Equiv.refl _)
  refine ⟨S.map F.toEmbedding, ⟨?_, by rw [Finset.card_map, hS.card_eq]⟩, fun q h => ?_⟩
  · rw [Finset.coe_map]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ hne
    obtain ⟨⟨i, hi⟩, j, k, hjk, hj, hk⟩ := hS.isClique hs hs' fun h => hne (h ▸ rfl)
    exact ⟨⟨e i, by simpa [F] using hi⟩, e j, e k, e.injective.ne hjk, by simpa [F] using hj,
      by simpa [F] using hk⟩
  · have h1 := hq (F.symm q) fun s hs => by
      have h2 := h (F s) (Finset.mem_map_of_mem _ hs)
      rw [Finset.mem_map_equiv] at h2
      have h3 : s + F.symm q = F.symm (F s + q) := funext fun i => by simp [F]
      exact h3 ▸ h2
    funext i
    have := congrFun h1 (e.symm i)
    simpa [F] using this

/-! ### The table of blocks -/

/-- The six symbols `0, 0', 1, 1', 2, 3` are represented by the numbers from `0` to `5`. The
opposite pairs are `0, 2` and `0', 2` as well as `1, 3` and `1', 3`. -/
def Opposite (x y : Fin 6) : Prop :=
  (x.1 < 2 ∧ y = 4) ∨ (y.1 < 2 ∧ x = 4) ∨
    ((x = 2 ∨ x = 3) ∧ y = 5) ∨ ((y = 2 ∨ y = 3) ∧ x = 5)

instance (x y : Fin 6) : Decidable (Opposite x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- **The table of blocks** for the symbols `0, 0', 1, 1', 2, 3`, in this order. Table 2 of
arXiv:math/9210222 (J. C. Lagarias, P. W. Shor). -/
def blockList : Fin 6 → List (ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) :=
  ![[(0, 0, 0, 0), (0, 0, 1, 2), (0, 2, 1, 3), (0, 2, 3, 0), (0, 3, 3, 2), (1, 0, 2, 0),
    (2, 1, 0, 0), (2, 1, 1, 2), (2, 2, 2, 0), (2, 3, 0, 1), (2, 3, 2, 2), (3, 1, 3, 2)],
   [(0, 3, 0, 3), (1, 0, 1, 1), (1, 1, 1, 3), (1, 1, 3, 0), (1, 3, 2, 3), (1, 3, 3, 1),
    (2, 2, 1, 1), (3, 0, 0, 1), (3, 0, 2, 2), (3, 1, 0, 3), (3, 2, 2, 3), (3, 2, 3, 1)],
   [(1, 0, 0, 0), (1, 0, 1, 2), (1, 2, 1, 3), (1, 2, 3, 0), (1, 3, 3, 2), (2, 0, 2, 0),
    (3, 1, 0, 0), (3, 1, 1, 2), (3, 2, 2, 0), (3, 3, 0, 1), (3, 3, 2, 2), (0, 1, 3, 2)],
   [(1, 3, 0, 3), (2, 0, 1, 1), (2, 1, 1, 3), (2, 1, 3, 0), (2, 3, 2, 3), (2, 3, 3, 1),
    (3, 2, 1, 1), (0, 0, 0, 1), (0, 0, 2, 2), (0, 1, 0, 3), (0, 2, 2, 3), (0, 2, 3, 1)],
   [(0, 2, 1, 1), (1, 1, 3, 2), (2, 3, 0, 3), (3, 0, 2, 0)],
   [(1, 2, 1, 1), (2, 1, 3, 2), (3, 3, 0, 3), (0, 0, 2, 0)]]

/-- A quadruple as a vector. -/
def toVector (p : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) : Fin 4 → ZMod 4 :=
  ![p.1, p.2.1, p.2.2.1, p.2.2.2]

theorem toVector_injective : Function.Injective toVector := fun p q h => by
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨a', b', c', d'⟩ := q
  have h0 : a = a' := congrFun h 0
  have h1 : b = b' := congrFun h 1
  have h2 : c = c' := congrFun h 2
  have h3 : d = d' := congrFun h 3
  rw [h0, h1, h2, h3]

/-- The set of the blocks of a symbol. -/
def block (x : Fin 6) : Finset (Fin 4 → ZMod 4) :=
  (blockList x).toFinset.map ⟨toVector, toVector_injective⟩

theorem mem_block {x : Fin 6} {u : Fin 4 → ZMod 4} :
    u ∈ block x ↔ ∃ p ∈ blockList x, toVector p = u := by
  simp [block]

theorem card_block (x : Fin 6) : (block x).card = if x.1 < 4 then 12 else 4 := by
  rw [block, Finset.card_map]
  revert x
  decide +kernel

/-- The two quadruples differ by two modulo four in some entry. -/
def DifferByTwo (u v : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) : Prop :=
  u.1 - v.1 = 2 ∨ u.2.1 - v.2.1 = 2 ∨ u.2.2.1 - v.2.2.1 = 2 ∨ u.2.2.2 - v.2.2.2 = 2

instance (u v : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) : Decidable (DifferByTwo u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem DifferByTwo.adj {u v : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4} (h : DifferByTwo u v) :
    (cubeGraph (Fin 4)).Adj (toVector u) (toVector v) := by
  rcases h with h | h | h | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]

/-- The translation by `q` maps the blocks of the symbol `x` to blocks of the symbol `y`. -/
def MapsBlocks (q : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) (x y : Fin 6) : Prop :=
  ∀ u ∈ blockList x, u + q ∈ blockList y

instance (q : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) (x y : Fin 6) : Decidable (MapsBlocks q x y) :=
  inferInstanceAs (Decidable (∀ u ∈ blockList x, _))

/-- **The sets of blocks satisfy the three conditions for the substitution.** -/
theorem isBlockFamily_block : IsBlockFamily Opposite block where
  isClique := by
    have h : ∀ x, ∀ u ∈ blockList x, ∀ v ∈ blockList x, u = v ∨
        DifferByTwo u v ∧
          ((u.1 ≠ v.1 ∧ u.2.1 ≠ v.2.1) ∨ (u.1 ≠ v.1 ∧ u.2.2.1 ≠ v.2.2.1) ∨
            (u.1 ≠ v.1 ∧ u.2.2.2 ≠ v.2.2.2) ∨ (u.2.1 ≠ v.2.1 ∧ u.2.2.1 ≠ v.2.2.1) ∨
            (u.2.1 ≠ v.2.1 ∧ u.2.2.2 ≠ v.2.2.2) ∨ (u.2.2.1 ≠ v.2.2.1 ∧ u.2.2.2 ≠ v.2.2.2)) := by
      decide +kernel
    intro x u hu v hv huv
    obtain ⟨p, hp, rfl⟩ := mem_block.mp hu
    obtain ⟨q, hq, rfl⟩ := mem_block.mp hv
    obtain ⟨h1, h2⟩ := (h x p hp q hq).resolve_left fun h => huv (h ▸ rfl)
    refine ⟨h1.adj, ?_⟩
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2
    exacts [⟨0, 1, by decide, h2⟩, ⟨0, 2, by decide, h2⟩, ⟨0, 3, by decide, h2⟩,
      ⟨1, 2, by decide, h2⟩, ⟨1, 3, by decide, h2⟩, ⟨2, 3, by decide, h2⟩]
  disjoint := by
    have h : ∀ x y, x = y ∨ ∀ u ∈ blockList x, u ∉ blockList y := by
      decide +kernel
    intro x y hxy
    refine Finset.disjoint_left.mpr fun u hu hu' => ?_
    obtain ⟨p, hp, rfl⟩ := mem_block.mp hu
    obtain ⟨q, hq, hqp⟩ := mem_block.mp hu'
    exact (h x y).resolve_left hxy p hp (toVector_injective hqp ▸ hq)
  adj := by
    have h : ∀ x y, Opposite x y → ∀ u ∈ blockList x, ∀ v ∈ blockList y, DifferByTwo u v := by
      decide +kernel
    intro x y hxy u hu v hv
    obtain ⟨p, hp, rfl⟩ := mem_block.mp hu
    obtain ⟨q, hq, rfl⟩ := mem_block.mp hv
    exact (h x y hxy p hp q hq).adj

theorem zero_mem_block_zero : (0 : Fin 4 → ZMod 4) ∈ block 0 :=
  mem_block.mpr ⟨(0, 0, 0, 0), by decide +kernel, by decide⟩

/-- If a translation maps the blocks of the symbol `0` and the blocks of the symbol `1` to blocks of
some symbols, then it is the identity. -/
theorem eq_zero_of_translation_block {q : Fin 4 → ZMod 4} {x y : Fin 6}
    (hx : ∀ u ∈ block 0, u + q ∈ block x) (hy : ∀ u ∈ block 2, u + q ∈ block y) : q = 0 := by
  have h : ∀ x y, ∀ q ∈ blockList x, MapsBlocks q 0 x → MapsBlocks q 2 y → q = 0 := by
    decide +kernel
  have h1 := hx 0 zero_mem_block_zero
  rw [zero_add] at h1
  obtain ⟨p, hp, rfl⟩ := mem_block.mp h1
  have hadd (u : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) :
      toVector (u + p) = toVector u + toVector p := by
    funext i
    fin_cases i <;> rfl
  have key {z w : Fin 6} (hz : ∀ u ∈ block z, u + toVector p ∈ block w) :
      MapsBlocks p z w := fun u hu => by
    obtain ⟨r, hr, h2⟩ := mem_block.mp (hz _ (mem_block.mpr ⟨u, hu, rfl⟩))
    rw [← hadd] at h2
    exact toVector_injective h2 ▸ hr
  rw [h x y p hp (key hx) (key hy)]
  decide

/-! ### Dimension twelve -/

/-- The table of symbols for the dimension twelve. Table 1 of arXiv:math/9210222 (J. C. Lagarias,
P. W. Shor). -/
def symbolsTwelve : Fin 8 → Fin 3 → Fin 6 :=
    ![![0, 0, 0], ![4, 0, 2], ![2, 4, 0], ![0, 2, 4], ![4, 1, 5], ![5, 4, 1], ![1, 5, 4], ![4,
    4, 4]]

theorem isSymbolClique_twelve : IsSymbolClique Opposite symbolsTwelve := by
  unfold IsSymbolClique
  decide +kernel

/-- **A clique with `2^12` elements in the Keller graph for the dimension twelve**, which is not
invariant under any translation except the identity. -/
theorem exists_isNClique_twelve : ∃ S : Finset (Fin 12 → ZMod 4),
    (kellerGraph (Fin 12)).IsNClique (2 ^ 12) S ∧ ∀ q, (∀ s ∈ S, s + q ∈ S) → q = 0 := by
  have hB : ∀ _ : Fin 3, IsBlockFamily Opposite block := fun _ => isBlockFamily_block
  have hR := isSymbolClique_twelve
  refine exists_isNClique_of_card_eq (ι := Σ _ : Fin 3, Fin 4) (by simp)
    (S := substitution (fun _ => block) symbolsTwelve) ⟨isClique_substitution hB hR, ?_⟩
    fun q hq => ?_
  · rw [card_substitution hB hR]
    simp only [card_block]
    decide +kernel
  · have hrow := exists_row_of_translation hB hR (fun i c => Finset.card_pos.mp (by
      rw [card_block]; split_ifs <;> norm_num)) hq
    have h0 : ∀ c, symbolsTwelve 0 c = 0 := by decide +kernel
    have h1 : ∀ c, ∃ i, symbolsTwelve i c = 2 := by decide +kernel
    funext ⟨c, k⟩
    obtain ⟨j, hj⟩ := hrow 0
    obtain ⟨i, hi⟩ := h1 c
    obtain ⟨j', hj'⟩ := hrow i
    have h2 := eq_zero_of_translation_block (q := fun k => q ⟨c, k⟩)
      (h0 c ▸ hj c) (hi ▸ hj' c)
    exact congrFun h2 k

/-! ### Dimension ten -/

/-- The lengths of the blocks for the dimension ten: two columns are not changed, and in two columns
blocks of length four are substituted. -/
def blockIndex : Fin 2 ⊕ Fin 2 → Type
  | Sum.inl _ => Fin 1
  | Sum.inr _ => Fin 4

instance : ∀ c, Fintype (blockIndex c)
  | Sum.inl _ => inferInstanceAs (Fintype (Fin 1))
  | Sum.inr _ => inferInstanceAs (Fintype (Fin 4))

/-- The blocks of length one for the columns that are not changed. No blocks belong to the symbols
`0'` and `1'`, which do not occur in these columns. -/
def pointBlock : Fin 6 → Finset (Fin 1 → ZMod 4) :=
  ![{![0]}, ∅, {![1]}, ∅, {![2]}, {![3]}]

theorem isBlockFamily_pointBlock : IsBlockFamily Opposite pointBlock where
  isClique := by
    have h : ∀ x, ∀ u ∈ pointBlock x, ∀ v ∈ pointBlock x, u = v := by decide +kernel
    exact fun x u hu v hv huv => absurd (h x u hu v hv) huv
  disjoint := by decide +kernel
  adj := by
    have h : ∀ x y, Opposite x y → ∀ u ∈ pointBlock x, ∀ v ∈ pointBlock y,
        ∃ i, u i - v i = 2 := by
      decide +kernel
    exact h

/-- The sets of blocks for the dimension ten. -/
def blockTen : ∀ c, Fin 6 → Finset (blockIndex c → ZMod 4)
  | Sum.inl _ => pointBlock
  | Sum.inr _ => block

/-- The table of symbols for the dimension ten: the first and the last column of the paper are
followed by the two columns in which blocks are substituted. -/
def symbolsTen : Fin 16 → Fin 2 ⊕ Fin 2 → Fin 6 :=
  ![Sum.elim ![0, 0] ![0, 0],
    Sum.elim ![0, 4] ![0, 2],
    Sum.elim ![0, 5] ![4, 2],
    Sum.elim ![0, 0] ![4, 5],
    Sum.elim ![0, 4] ![5, 5],
    Sum.elim ![2, 0] ![0, 4],
    Sum.elim ![4, 0] ![2, 0],
    Sum.elim ![4, 4] ![2, 2],
    Sum.elim ![4, 0] ![4, 4],
    Sum.elim ![4, 2] ![5, 0],
    Sum.elim ![4, 4] ![5, 4],
    Sum.elim ![5, 4] ![2, 5],
    Sum.elim ![0, 2] ![4, 3],
    Sum.elim ![2, 4] ![3, 5],
    Sum.elim ![4, 5] ![5, 1],
    Sum.elim ![5, 0] ![1, 4]]

theorem isSymbolClique_ten : IsSymbolClique Opposite symbolsTen := by
  unfold IsSymbolClique
  decide +kernel

/-- **A clique with `2^10` elements in the Keller graph for the dimension ten**, which is not
invariant under any translation except the identity. -/
theorem exists_isNClique_ten : ∃ S : Finset (Fin 10 → ZMod 4),
    (kellerGraph (Fin 10)).IsNClique (2 ^ 10) S ∧ ∀ q, (∀ s ∈ S, s + q ∈ S) → q = 0 := by
  have hB : ∀ c, IsBlockFamily Opposite (blockTen c)
    | Sum.inl _ => isBlockFamily_pointBlock
    | Sum.inr _ => isBlockFamily_block
  have hR := isSymbolClique_ten
  have hcard : ∀ i c, (blockTen c (symbolsTen i c)).card =
      Sum.elim (fun _ => 1) (fun d => if (symbolsTen i (Sum.inr d)).1 < 4 then 12 else 4) c := by
    rintro i (d | d)
    · revert i d
      decide +kernel
    · exact card_block _
  refine exists_isNClique_of_card_eq (ι := Σ c, blockIndex c) (by decide +kernel)
    (S := substitution blockTen symbolsTen) ⟨isClique_substitution hB hR, ?_⟩ fun q hq => ?_
  · rw [card_substitution hB hR]
    simp only [hcard]
    decide +kernel
  · have hrow := exists_row_of_translation hB hR (fun i c => Finset.card_pos.mp (by
      rw [hcard]
      rcases c with c | c
      · exact one_pos
      · dsimp only [Sum.elim_inr]
        split_ifs <;> norm_num)) hq
    have h0 : ∀ c, symbolsTen 0 c = 0 := by decide +kernel
    have h1 : ∀ d, ∃ i, symbolsTen i (Sum.inr d) = 2 := by decide +kernel
    -- the translation is trivial in the columns with blocks
    have h2 (d : Fin 2) : (fun k => q ⟨Sum.inr d, k⟩) = 0 := by
      obtain ⟨j, hj⟩ := hrow 0
      obtain ⟨i, hi⟩ := h1 d
      obtain ⟨j', hj'⟩ := hrow i
      exact eq_zero_of_translation_block (h0 (Sum.inr d) ▸ hj (Sum.inr d)) (hi ▸ hj' (Sum.inr d))
    -- so the first row is mapped to itself
    obtain ⟨j, hj⟩ := hrow 0
    have h3 (d : Fin 2) : symbolsTen j (Sum.inr d) = 0 := by
      by_contra h
      have h5 := hj (Sum.inr d) 0 (by rw [h0]; exact zero_mem_block_zero)
      have h6 : (fun k => (0 : blockIndex (Sum.inr d) → ZMod 4) k + q ⟨Sum.inr d, k⟩) = 0 :=
        (funext fun k => zero_add _).trans (h2 d)
      rw [h6] at h5
      exact Finset.disjoint_left.mp (isBlockFamily_block.disjoint _ _ h) h5 zero_mem_block_zero
    have h7 : ∀ j, (∀ d, symbolsTen j (Sum.inr d) = 0) → j = 0 := by decide +kernel
    rw [h7 j h3] at hj
    funext ⟨c, k⟩
    rcases c with d | d
    · have h8 : ∀ u ∈ pointBlock 0, u = 0 := by decide +kernel
      have h9 : (0 : Fin 1 → ZMod 4) ∈ pointBlock 0 := by decide +kernel
      have h10 := hj (Sum.inl d) 0 (by rw [h0]; exact h9)
      rw [h0] at h10
      exact (zero_add _).symm.trans (congrFun (h8 _ h10) k)
    · exact congrFun (h2 d) k

end CubeTilings

end TopComb
