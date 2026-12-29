module

public import TopComb.GraphAsymptotics.PaddedDimension
public import TopComb.GraphAsymptotics.SetShear
public import TopComb.GraphAsymptotics.VertexSwap

/-!
# The functors `Tor_p` for one vertex

For a single vertex, `Tor_0` is the cokernel and `Tor_1` is the kernel of the vertex map, and the
other functors are zero. This file proves this and computes the dimensions for the polynomial ring
in one multiset: the module `S` with one basis vector for each content, on which one end `h₁` of a
pair acts by the addition of letters, and the other end `h₂` acts as zero. Here `Tor_0(S)` is
one-dimensional and concentrated in the content `0`, and `Tor_1(S)(c)` has the dimension `s - 1`,
where `s` is the number of different elements of the content `c ≠ 0`.

## Main results

* `TopComb.GraphAsymptotics.coneTorSingletonZeroIso`,
  `TopComb.GraphAsymptotics.coneTorSingletonOneIso`: `Tor_0` and `Tor_1` for one vertex.
* `TopComb.GraphAsymptotics.nonempty_killEnds_coneTor_singleton_iso`: two modules with the same
  vertex map, up to an isomorphism, have the same functors `Tor_p`.
* `TopComb.GraphAsymptotics.hasPaddedDim_coneTor_one_set`: **the complex of one variable** has
  padded bounded dimensions with the exponent `0`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Module
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

variable {X : Type u} [Fintype X] {I : Type} {F : Type u} [Field F]

/-! ### Kernel and cokernel of the vertex map -/

section Singleton

variable (w : ConeDatum X) (M : LetterModule X I F)

/-- For one vertex, `Tor_0` is the cokernel of the vertex map. -/
def coneTorSingletonZeroIso : (coneTor [w] 0).obj M ≅ cokernel ((vertexMap w).app M) :=
  coneTorConsZeroIso [] w M ≪≫ cokernel.mapIso _ _ ((vertexSource w).mapIso (coneTorNilIso M))
    ((killEnds w.ends).mapIso (coneTorNilIso M)) ((vertexMap w).naturality _).symm

instance mono_coneTorConsδ_nil : Mono (coneTorConsδ [] w M 0) :=
  (coneTor_cons_exact₃ [] w M 0).mono_g
    (((killEnds w.ends).map_isZero (isZero_coneTor [] Nat.one_pos M)).eq_zero_of_src _)

/-- For one vertex, `Tor_1` is the kernel of the vertex map. -/
def coneTorSingletonOneIso : (coneTor [w] 1).obj M ≅ kernel ((vertexMap w).app M) :=
  have : Mono (ShortComplex.mk (coneTorConsδ [] w M 0) ((vertexMap w).app ((coneTor [] 0).obj M))
    (coneTorConsδ_comp_vertexMap [] w M 0)).f := mono_coneTorConsδ_nil w M
  (coneTor_cons_exact₁ [] w M 0).fIsKernel.conePointUniqueUpToIso (limit.isLimit _) ≪≫
    kernel.mapIso _ _ ((vertexSource w).mapIso (coneTorNilIso M))
      ((killEnds w.ends).mapIso (coneTorNilIso M)) ((vertexMap w).naturality _).symm

variable {w M} {N : LetterModule X I F} {S : Set X}

/-- If two letter modules are isomorphic after the letters at the ends in `S` have been killed, and
if the isomorphism is compatible with the actions that define the vertex map for `w`, then `Tor_p`
for `w` are isomorphic after the letters at the ends in `S` have been killed. -/
theorem nonempty_killEnds_coneTor_singleton_iso (e : (killEnds S).obj M ≅ (killEnds S).obj N)
    (he : ∀ (c : LetterContent X I) (k : w.index) (i : LetterIndex c),
      (M.map (i.hom (w.pos k)) - M.map (i.hom (w.neg k))) ≫ e.hom.app c =
        e.hom.app i.rest ≫ (N.map (i.hom (w.pos k)) - N.map (i.hom (w.neg k)))) (p : ℕ) :
    Nonempty ((killEnds S).obj ((coneTor [w] p).obj M) ≅
      (killEnds S).obj ((coneTor [w] p).obj N)) := by
  let s : (killEnds S).obj ((vertexSource w).obj M) ≅ (killEnds S).obj ((vertexSource w).obj N) :=
    (killSourceIso w S).symm.app M ≪≫ (vertexSource w).mapIso e ≪≫ (killSourceIso w S).app N
  let t : (killEnds S).obj ((killEnds w.ends).obj M) ≅
      (killEnds S).obj ((killEnds w.ends).obj N) :=
    (killCommIso S w.ends).symm.app M ≪≫ (killEnds w.ends).mapIso e ≪≫
      (killCommIso S w.ends).app N
  have h : (killEnds S).map ((vertexMap w).app M) ≫ t.hom =
      s.hom ≫ (killEnds S).map ((vertexMap w).app N) := by
    ext c : 2
    have h1 : ((vertexMap w).app M).app c ≫ e.hom.app c =
        ((vertexSource w).map e.hom).app c ≫ ((vertexMap w).app N).app c := by
      refine vertexSource_hom_ext fun k i => ?_
      refine Eq.trans ?_ (vertexIncl_map_app_assoc e.hom k i (((vertexMap w).app N).app c)).symm
      refine (congrArg (· ≫ e.hom.app c) (vertexIncl_vertexMap k i)).trans ((he c k i).trans ?_)
      exact (congrArg (e.hom.app i.rest ≫ ·) (vertexIncl_vertexMap (M := N) k i)).symm
    have h2 : t.hom.app c = e.hom.app c :=
      (Category.id_comp _).trans (Category.comp_id (e.hom.app c))
    have h3 : s.hom.app c = ((vertexSource w).map e.hom).app c :=
      (Category.id_comp _).trans (Category.comp_id (((vertexSource w).map e.hom).app c))
    exact (congrArg (((vertexMap w).app M).app c ≫ ·) h2).trans
      (h1.trans (congrArg (· ≫ ((vertexMap w).app N).app c) h3).symm)
  match p with
  | 0 => exact ⟨(killEnds S).mapIso (coneTorSingletonZeroIso w M) ≪≫
      PreservesCokernel.iso (killEnds S) _ ≪≫ cokernel.mapIso _ _ s t h ≪≫
        (PreservesCokernel.iso (killEnds S) _).symm ≪≫
          (killEnds S).mapIso (coneTorSingletonZeroIso w N).symm⟩
  | 1 => exact ⟨(killEnds S).mapIso (coneTorSingletonOneIso w M) ≪≫
      PreservesKernel.iso (killEnds S) _ ≪≫ kernel.mapIso _ _ s t h ≪≫
        (PreservesKernel.iso (killEnds S) _).symm ≪≫
          (killEnds S).mapIso (coneTorSingletonOneIso w N).symm⟩
  | p + 2 =>
    have h4 (N : LetterModule X I F) : IsZero ((killEnds S).obj ((coneTor [w] (p + 2)).obj N)) :=
      (killEnds S).map_isZero (isZero_coneTor [w] (by simp) N)
    exact ⟨(h4 M).iso (h4 N)⟩

end Singleton

/-! ### The complex of one variable -/

namespace EndPlacement

open WordsAndSets

variable {ε : EndPlacement X PEmpty.{u + 1} PUnit.{u + 1}}

theorem content_one_set (p : WordsAndSets PEmpty.{u + 1} PUnit.{u + 1} I) :
    p.content = p.set PUnit.unit := by
  rw [WordsAndSets.content, finsum_of_isEmpty, zero_add, finsum_unique]

instance (c : Multiset I) : Unique (Part PEmpty.{u + 1} PUnit.{u + 1} c) where
  default := ⟨⟨PEmpty.elim, fun _ => c⟩, content_one_set _⟩
  uniq p := Subtype.ext (WordsAndSets.ext (Subsingleton.elim _ _) (funext fun _ =>
    (content_one_set p.1).symm.trans p.2))

/-- The module for one multiset has one basis vector for each content. -/
theorem letterDim_partModule_one_set (c : LetterContent X I) :
    letterDim (ε.partModule I F) c = 1 :=
  (finrank_eq_card_basis (Finsupp.basisSingleOne :
    Basis (Part PEmpty.{u + 1} PUnit.{u + 1} c.content) F _)).trans Fintype.card_unique

end EndPlacement

open WordsAndSets

variable {ε : EndPlacement X PEmpty.{u + 1} PUnit.{u + 1}} {a : Bool → X} {b : Bool}
  (h₁ : ε.place (a b) = some (.inr PUnit.unit)) (h₂ : ε.place (a !b) = none)
include h₁ h₂

/-- The vertex map for one multiset is not zero for a content different from zero. -/
theorem vertexMap_one_set_app_ne_zero {c : LetterContent X I} (hc : c.content ≠ 0) :
    ((vertexMap (pairCone a)).app (ε.partModule I F)).app c ≠ 0 := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hc
  let i : LetterIndex c := ⟨x, ⟨c.content.erase x⟩, Multiset.cons_erase hx⟩
  let v : Part PEmpty.{u + 1} PUnit.{u + 1} i.rest.content →₀ F := Finsupp.single default 1
  intro h
  have h1 := (vertexIncl_vertexMap (M := ε.partModule I F) (v := pairCone a) PUnit.unit
    i).symm.trans
    ((congrArg (vertexIncl (pairCone a) _ PUnit.unit i ≫ ·) h).trans comp_zero)
  have h2 : (ε.partModule I F).map (i.hom (a b)) = 0 := by
    have h3 := ε.partModule_map_hom_eq_zero (F := F) h₂ i
    cases b
    · exact (sub_zero _).symm.trans ((congrArg _ h3.symm).trans h1)
    · exact neg_eq_zero.1 ((zero_sub _).symm.trans ((congrArg (· - _) h3.symm).trans h1))
  have h4 := ε.partIncl_partModule_map_hom (F := F) h₁ i v
  rw [h2, partIncl_single, addLinear_single] at h4
  exact one_ne_zero (Finsupp.single_eq_zero.1 (h4.symm.trans (map_zero _)))

/-- The rank of the vertex map for one multiset. -/
theorem one_le_finrank_range_one_set {M : LetterModule X I F} [∀ c, FiniteDimensional F (M.obj c)]
    (e : M ≅ ε.partModule I F)
    {c : LetterContent X I} (hc : c.content ≠ 0) :
    1 ≤ finrank F (LinearMap.range (vertexLinear (pairCone a) M c)) := by
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  intro h
  refine vertexMap_one_set_app_ne_zero (F := F) h₁ h₂ hc ?_
  have h1 : ((vertexMap (pairCone a)).app M).app c = 0 :=
    ModuleCat.hom_ext ((vertexMap_app_app _ _ _).trans h)
  have h2 := (vertexMap (pairCone a)).naturality e.inv
  have h3 : ((vertexMap (pairCone a)).app (ε.partModule I F)).app c ≫
      ((killEnds (pairCone a).ends).map e.inv).app c = 0 :=
    ((NatTrans.congr_app h2 c).symm.trans (congrArg
      (((vertexSource (pairCone a)).map e.inv).app c ≫ ·) h1)).trans comp_zero
  exact (cancel_mono (((killEnds (pairCone a).ends).map e.inv).app c)).1 (h3.trans zero_comp.symm)

/-- **The complex of one variable**: the dimensions of `Tor_p` for one multiset, on which one end of
a pair acts by the addition of letters and the other one as zero, are padded bounded with the
exponent `0`. -/
theorem hasPaddedDim_coneTor_one_set (p : ℕ) :
    HasPaddedDim 0 ((coneTor [pairCone a] p).obj (ε.partModule ℕ F)) := by
  let M := (coneTor [] 0).obj (ε.partModule ℕ F)
  let r (c : Multiset ℕ) : ℕ :=
    finrank F (LinearMap.range (vertexLinear (pairCone a) M (⟨c⟩ : LetterContent X ℕ)))
  have hr {c : Multiset ℕ} (hc : c ≠ 0) : 1 ≤ r c :=
    one_le_finrank_range_one_set h₁ h₂ (coneTorNilIso _) hc
  have hM (c : LetterContent X ℕ) : letterDim M c = 1 :=
    (letterDim_congr (coneTorNilIso _) c).trans (EndPlacement.letterDim_partModule_one_set c)
  match p with
  | 0 =>
    have h1 (c : Multiset ℕ) : letterDim ((coneTor [pairCone a] 0).obj (ε.partModule ℕ F)) ⟨c⟩ +
        r c = letterDim M ⟨c⟩ := finrank_homology_vertexCone_zero (pairCone a)
      ((ChainComplex.single₀ _).obj (ε.partModule ℕ F)) ⟨c⟩
    refine fun α => ⟨1, fun j => ?_⟩
    have h2 := (h1 (padZeros j α)).trans (hM _)
    by_cases h3 : padZeros j α = 0
    · have h4 := congrArg Multiset.card h3
      rw [card_padZeros, Multiset.card_zero, Nat.add_eq_zero_iff] at h4
      obtain rfl : j = 0 := h4.1
      rw [Nat.multichoose_zero_right]
      dsimp only
      omega
    · have h4 := hr h3
      dsimp only
      omega
  | 1 =>
    have h1 (c : Multiset ℕ) : letterDim ((coneTor [pairCone a] 1).obj (ε.partModule ℕ F)) ⟨c⟩ +
        finrank F (LinearMap.range (vertexLinear (pairCone a) ((coneTor [] 1).obj
          (ε.partModule ℕ F)) (⟨c⟩ : LetterContent X ℕ))) + r c =
        letterDim ((coneTor [] 1).obj (ε.partModule ℕ F)) ⟨c⟩ +
          1 * ∑ l ∈ c.toFinset, letterDim M ⟨c.erase l⟩ :=
      finrank_homology_vertexCone_succ (pairCone a)
        ((ChainComplex.single₀ _).obj (ε.partModule ℕ F)) 0 ⟨c⟩
    refine fun α => ⟨Multiset.card α, fun j => ?_⟩
    have h2 := h1 (padZeros j α)
    rw [letterDim_eq_zero (isZero_coneTor [] Nat.one_pos _), Finset.sum_congr rfl fun l _ => hM _,
      Finset.sum_const, smul_eq_mul, mul_one, one_mul, zero_add] at h2
    have h3 : (padZeros j α).toFinset.card ≤ Multiset.card α + 1 := by
      refine (Finset.card_le_card (t := insert 0 (α.map (· + 1)).toFinset) fun x hx => ?_).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Multiset.toFinset_card_le _).trans (Multiset.card_map _ _).le) 1))
      rw [Multiset.mem_toFinset, padZeros, Multiset.mem_add] at hx
      exact Finset.mem_insert.2 (hx.imp Multiset.eq_of_mem_replicate Multiset.mem_toFinset.2)
    dsimp only
    have h4 : letterDim ((coneTor [pairCone a] 1).obj (ε.partModule ℕ F)) ⟨padZeros j α⟩ ≤
        Multiset.card α := by
      by_cases h5 : padZeros j α = 0
      · rw [h5, Multiset.toFinset_zero, Finset.card_empty] at h2
        rw [h5]
        omega
      · have h6 := hr h5
        omega
    rcases Nat.eq_zero_or_pos (Multiset.card α) with h5 | h5
    · rw [h5] at h4 ⊢
      omega
    · exact h4.trans (Nat.le_mul_of_pos_right _ (multichoose_pos (by omega) j))
  | p + 2 => exact .of_isZero (isZero_coneTor _ (by simp) _)

end TopComb.GraphAsymptotics
