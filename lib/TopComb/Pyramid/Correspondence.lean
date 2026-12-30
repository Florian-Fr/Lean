module

public import TopComb.Pyramid.Extended
public import TopComb.BandDiamonds.Metric

/-!
# The sampled Mayer–Vietoris pyramid

A finite sequence of regular cuts and two empty outer levels suffice.
The extended decomposition is on the actual ordinary and relative
homology groups. The occurrence labels retain their multiplicities.
See §3 of Gasparovic et al., arXiv:1903.08298.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

open CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance TopComb.BandPairs

variable {X : Type u} [TopologicalSpace X] {k : Type u} [Field k]
    {I : Type} {β : I → Bar} {s : ℕ → ℝ} {hs : Monotone s} {n p : ℕ}
    (f : Height X (s n)) (lo : ∀ x, s 0 ≤ f.val x) (hi : ∀ x, f.val x < s n)
    (G : Grid k β f.val hs n) (ok : ∀ z, (β z).Interior n)

open TopComb.BandDiamonds TauCeti AlgebraicTopology

/-- The extended bars in degree p are exactly the sweep labels with
the indicated degree after the endpoint transformation. -/
def Correspondence (f : Height X (s n)) (hs : Monotone s) (D : Diagrams k f.val hs n) :=
  (∀ z, (parse D z).Interior n) ∧
  ∀ p, Nonempty (IntervalDecomposition (sampled f k p hs)
    (fun z : {z // p = (parse D z).shifted} => support (parse D z.val) n))

variable {f} (D : Diagrams k f.val hs n)

/-- No occurrence can reach an empty exterior level. -/
theorem excludes (h₀ : ∀ x, s 0 < f.val x) (hn : ∀ x, f.val x < s n)
    (p : ℕ) (z : (D p).Label) (x : Band n)
    (hx : x ∈ trace clock ((D p).point z)) : 0 < x.index ∧ x.index < 2*n := by
  by_contra h
  have he : IsEmpty {v | f.val v ∈ Band.slab s x} := by
    refine ⟨fun v => ?_⟩
    have hv : s x.left ≤ f.val v ∧ f.val v ≤ s x.right := v.property
    rcases (show x.index = 0 ∨ x.index = 2*n by have := x.bound; omega) with he|he
    · rw [show x.right = 0 by unfold Band.right; omega] at hv
      exact (h₀ v).not_ge hv.2
    rw [show x.left = n by unfold Band.left; omega] at hv
    exact (hn v).not_ge hv.1
  have hz : Limits.IsZero ((homology k p (sweep f.val n hs)).obj x) := by
    let Y := TopCat.of {v | f.val v ∈ Band.slab s x}
    have : IsEmpty Y := he
    by_cases hp : p = 0
    · rw [hp]
      exact isZero_singularHomologyFunctor_zero_of_isEmpty (ModuleCat.of k k) Y
    exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} k)
      p (ModuleCat.of k k) Y hp
  have := ModuleCat.subsingleton_of_isZero hz
  exact ((D p).decomposition.basis x).ne_zero ⟨z,hx⟩ (Subsingleton.elim _ _)

theorem interior (h₀ : ∀ x, s 0 < f.val x) (hn : ∀ x, f.val x < s n)
    (z : Occ D) : (parse D z).Interior n := by
  rcases z with ⟨p,z⟩
  obtain ⟨i,hi⟩ := (D p).birth z
  obtain ⟨j,hj⟩ := (D p).death z
  have hu := excludes D h₀ hn p z i ⟨hi.ge,hi.le.trans ((D p).point z).ordered⟩
  have hv := excludes D h₀ hn p z j ⟨((D p).point z).ordered.trans hj.ge,hj.le⟩
  simp only [Bar.Interior,parse,← hi,← hj,clock,Nat.floor_natCast]
  exact ⟨hu.1,hv.2⟩

/-- The complete sequence of diamonds for a regular sweep. -/
theorem regular_tiles (k : Type u) [Field k] (hf : Continuous f.val)
    (hm : StrictMono s) (hr : ∀ i, i ≤ n → Regular f.val (s i)) :
    ExactTiles k f.val hm.monotone n := by
  intro i j h hn
  exact diamond k hf (hm (Nat.lt_succ_self i)) (hm.monotone h) (hm (Nat.lt_succ_self j))
    (hr _ (by omega)) (hr _ (by omega))

/-- Each choice of sweep decomposition gives the specified extended decomposition. -/
theorem correspondence (h₀ : ∀ x, s 0 < f.val x) (hn : ∀ x, f.val x < s n)
    (ex : ExactTiles k f.val hs n) : Correspondence f hs D := by
  have h := interior D h₀ hn
  exact ⟨h,fun p => ⟨extendedDecomposition f (fun x => (h₀ x).le) hn (gridOf D ex) h p⟩⟩

/-- The finite pyramid starting with pointwise finite homology of a sweep. -/
theorem sampled_pyramid (k : Type u) [Field k] (hf : Continuous f.val)
    (hm : StrictMono s) (hr : ∀ i, i ≤ n → Regular f.val (s i))
    (h₀ : ∀ x, s 0 < f.val x) (hn : ∀ x, f.val x < s n)
    (hp : ∀ p, IsPointwiseFinite (homology k p (sweep f.val n hm.monotone))) :
    Correspondence f hm.monotone (diagrams hp) :=
  correspondence _ h₀ hn (regular_tiles k hf hm hr)

end TopComb.Pyramid
