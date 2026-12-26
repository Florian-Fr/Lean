module

public import TopComb.SubwordComplexes.BruhatPoset
public import TopComb.SubwordComplexes.RemovalSequences
public import TopComb.Shelling.SimplicialComplex
public import TopComb.Shelling.ThinPoset
public import TauCeti.GroupTheory.Coxeter.LongestElement
import Mathlib.Data.Set.Finite.List

/-!
# Bruhat intervals are shellable

Let `(W, S)` be a Coxeter system and `u ≤ v` in the Bruhat order.

* `TopComb.BruhatPoset.isShellable_orderComplex_Ioo`: **the order complex of the open interval
  `(u, v)` is shellable** (A. Björner and M. Wachs). The maximal chains are ordered
  lexicographically by the positions of the letters that are removed from a fixed reduced word for
  `v`.
* `TopComb.BruhatPoset.isCombinatorialSphere_orderComplex_Ioo`,
  `TopComb.BruhatPoset.nonempty_homeomorph_sphere_Ioo`: **the order complex of `(u, v)` is a sphere
  of dimension `ℓ v - ℓ u - 2`**, since the Bruhat order is thin.
* `TopComb.BruhatPoset.nonempty_homeomorph_sphere_of_isLongest`: for a finite Coxeter group with
  longest element `w₀`, the order complex of `W \ {1, w₀}` is a sphere of dimension `ℓ w₀ - 2`.

## References

* A. Björner, M. Wachs, *Bruhat order of Coxeter groups and shellability*, Adv. Math. 43 (1982),
  87–100.
* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984), 7–16.
-/

@[expose] public section

open Finset CoxeterSystem PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.BruhatPoset

open SubwordComplex

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {u v : BruhatPoset cs}

section Chains

variable {ι : Type*} [LinearOrder ι] {q : ι → B} {S : Finset ι} {l : List ι}

variable (q S u v) in
open Classical in
/-- The part of the chain of a removal sequence between `u` and `v`. -/
noncomputable def chainIoo (l : List ι) : Finset (Set.Ioo u v) :=
  ((removalChain cs q S l).map (of cs)).toFinset.subtype (· ∈ Set.Ioo u v)

theorem mem_chainIoo {x : Set.Ioo u v} :
    x ∈ chainIoo u v q S l ↔ val x.1 ∈ removalChain cs q S l := by
  classical
  rw [chainIoo, Finset.mem_subtype, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun h => ⟨_, h, rfl⟩⟩

variable (hS : cs.IsReduced (subword q S)) (hv : cs.wordProd (subword q S) = val v)

include hS hv

/-- The elements of the chain different from `u` are in the open interval. -/
theorem mem_Ioo_of_mem_removalChain (hl : IsRemoval cs q (val u) S l) {x : W}
    (hx : x ∈ removalChain cs q S l) (hxu : x ≠ val u) : of cs x ∈ Set.Ioo u v := by
  obtain ⟨h₁, h₂, h₃⟩ := hl.of_mem_removalChain hS hx
  refine ⟨lt_of_le_of_ne h₁ fun h => hxu (congrArg val h).symm,
    lt_of_le_of_ne (hv ▸ h₂ : cs.BruhatLE x (val v)) fun h => ?_⟩
  have h₄ : x = val v := congrArg val h
  rw [card_eq_length hS, hv, h₄] at h₃
  exact h₃.false

/-- The lexicographic order of the removal sequences is a shelling. -/
theorem isNonpureShellingOrder_chainIoo {d : ℕ}
    (hd : cs.length (val v) = cs.length (val u) + d + 2) :
    IsNonpureShellingOrder fun l : {l : List ι // IsRemoval cs q (val u) S l} =>
      chainIoo u v q S l.1 := by
  have hc := card_eq_length hS
  rw [hv] at hc
  refine ⟨fun ⟨l, hl⟩ => ?_, fun ⟨a, ha⟩ ⟨b, hb⟩ hab => Subtype.ext ?_,
    fun ⟨a, ha⟩ ⟨b, hb⟩ hab => ?_⟩
  · have h₁ := hl.length_add_eq hS
    cases l with
    | nil =>
      rw [List.length_nil] at h₁
      omega
    | cons p l =>
      obtain ⟨h₂, h₃, h₄⟩ := isRemoval_cons.1 hl
      refine ⟨⟨_, mem_Ioo_of_mem_removalChain hS hv hl List.mem_cons_self fun h => ?_⟩,
        mem_chainIoo.2 List.mem_cons_self⟩
      have h₅ := card_eq_length h₃
      have h₆ := card_erase_add_one h₂
      rw [h] at h₅
      omega
  · exact ha.eq_of_removalChain_subset hS hb fun x hx hxu =>
      mem_chainIoo.1 (hab (mem_chainIoo.2 hx :
        (⟨of cs x, mem_Ioo_of_mem_removalChain hS hv ha hx hxu⟩ : Set.Ioo u v) ∈ _))
  · obtain ⟨c, hc, hcb, x, hx, hxu, hxa, h⟩ := ha.exists_exchange hS hb hab
    refine ⟨⟨c, hc⟩, hcb, ⟨of cs x, mem_Ioo_of_mem_removalChain hS hv hb hx hxu⟩,
      mem_chainIoo.2 hx, fun h' => hxa (mem_chainIoo.1 h'), ?_⟩
    rintro y ⟨hy, hyx⟩
    exact mem_chainIoo.2 (h _ (mem_chainIoo.1 hy) fun e => hyx (Subtype.ext (val.injective e)))

/-- A finite set of elements of the open interval is a chain if and only if it is contained in the
chain of a removal sequence. -/
theorem mem_orderComplex_Ioo_iff (huv : u ≤ v) {σ : Finset (Set.Ioo u v)} :
    σ ∈ (orderComplex (Set.Ioo u v)).toPreAbstractSimplicialComplex ↔
      σ.Nonempty ∧ ∃ l : {l : List ι // IsRemoval cs q (val u) S l}, σ ⊆ chainIoo u v q S l.1 := by
  classical
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · have h₁ : ∀ x ∈ σ.image fun x => val x.1, cs.BruhatLE (val u) x ∧
        cs.BruhatLE x (cs.wordProd (subword q S)) ∧ x ≠ cs.wordProd (subword q S) := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := mem_image.1 hx
      rw [hv]
      exact ⟨le_iff.1 y.2.1.le, le_iff.1 y.2.2.le, fun e => y.2.2.ne (val.injective e)⟩
    have h₂ : ∀ x ∈ σ.image (fun x => val x.1), ∀ y ∈ σ.image fun x => val x.1,
        cs.BruhatLE x y ∨ cs.BruhatLE y x := by
      intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
      exact h.total (mem_coe.2 hx') (mem_coe.2 hy')
    obtain ⟨l, hl, hσ⟩ := exists_isRemoval hS (u := val u) (hv ▸ le_iff.1 huv) _ h₁ h₂
    exact ⟨⟨l, hl⟩, fun x hx => mem_chainIoo.2 (hσ _ (mem_image_of_mem _ hx))⟩
  · rintro ⟨⟨l, hl⟩, hσ⟩ x hx y hy -
    exact hl.bruhatLE_or_bruhatLE hS (mem_chainIoo.1 (hσ hx)) (mem_chainIoo.1 (hσ hy))

end Chains

/-- **Bruhat intervals are shellable.** Let `u ≤ v` in the Bruhat order of a Coxeter group with
`ℓ v = ℓ u + d + 2`. Then the order complex of the open interval `(u, v)` is shellable of dimension
`d`. This is a theorem of A. Björner and M. Wachs, *Bruhat order of Coxeter groups and shellability*
(1982). -/
theorem isShellable_orderComplex_Ioo {d : ℕ} (huv : u ≤ v)
    (hd : cs.length (val v) = cs.length (val u) + d + 2) :
    (orderComplex (Set.Ioo u v)).IsShellable d := by
  obtain ⟨n, q, hr, hv⟩ := exists_subword cs (val v)
  have : Finite {l : List (Fin n) // IsRemoval cs q (val u) univ l} := by
    refine Set.Finite.to_subtype (s := {l | IsRemoval cs q (val u) univ l})
      ((List.finite_length_eq (Fin n) (n - cs.length (val u))).subset fun l hl => ?_)
    have h := IsRemoval.length_add_eq hr hl
    rw [card_univ, Fintype.card_fin] at h
    change l.length = _
    omega
  rw [AbstractSimplicialComplex.isShellable_def, isShellable_iff_isNonpureShellable]
  refine ⟨(isNonpureShellingOrder_chainIoo hr hv hd).isNonpureShellable
    fun σ => mem_orderComplex_Ioo_iff hr hv huv, ?_⟩
  have := Order.isPure_orderComplex_Ioo u v
  rwa [grade_eq, grade_eq, show cs.length (val v) - cs.length (val u) - 2 = d by omega] at this

/-- **Open Bruhat intervals are spheres**: if `u ≤ v` and `ℓ v = ℓ u + d + 2`, the order complex of
`(u, v)` is a combinatorial `d`-sphere. This is a theorem of A. Björner and M. Wachs, *Bruhat order
of Coxeter groups and shellability* (1982). -/
theorem isCombinatorialSphere_orderComplex_Ioo [DecidableEq (BruhatPoset cs)] {d : ℕ} (huv : u ≤ v)
    (hd : cs.length (val v) = cs.length (val u) + d + 2) :
    (orderComplex (Set.Ioo u v)).toPreAbstractSimplicialComplex.IsCombinatorialSphere d :=
  isCombinatorialSphere_orderComplex_Ioo_of_isThinPoset isThinPoset huv hd
    (isShellable_orderComplex_Ioo huv hd)

/-- **The order complex of an open Bruhat interval** `(u, v)` with `u ≤ v` and `ℓ v = ℓ u + d + 2`
is homeomorphic to the sphere of dimension `d` (A. Björner and M. Wachs, 1982). -/
theorem nonempty_homeomorph_sphere_Ioo {d : ℕ} (huv : u ≤ v)
    (hd : cs.length (val v) = cs.length (val u) + d + 2) :
    Nonempty ((orderComplex (Set.Ioo u v)).Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  classical
  exact AbstractSimplicialComplex.IsCombinatorialSphere.nonempty_homeomorph_sphere_realization
    (isCombinatorialSphere_orderComplex_Ioo huv hd)

/-- **The Bruhat order of a finite Coxeter group.** Let `w₀` be the longest element and
`ℓ w₀ = d + 2`. The order complex of the elements different from `1` and `w₀` is homeomorphic to the
sphere of dimension `d`. -/
theorem nonempty_homeomorph_sphere_of_isLongest {w₀ : W} (hw : cs.IsLongest w₀) {d : ℕ}
    (hd : cs.length w₀ = d + 2) :
    Nonempty ((orderComplex {u : BruhatPoset cs // val u ≠ 1 ∧ val u ≠ w₀}).Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  have h : Set.Ioo (⊥ : BruhatPoset cs) (of cs w₀) = {u | val u ≠ 1 ∧ val u ≠ w₀} := by
    ext u
    refine and_congr (bot_lt_iff_ne_bot.trans (val.injective.ne_iff (y := ⊥)).symm) ?_
    exact ⟨fun h e => h.ne (val.injective e), fun h => lt_of_le_of_ne (hw.bruhatLE (val u))
      fun e => h (congrArg val e)⟩
  have h' := nonempty_homeomorph_sphere_Ioo (u := (⊥ : BruhatPoset cs)) (v := of cs w₀) (d := d)
    bot_le (by rw [val_bot, val_of, cs.length_one, hd, zero_add])
  rw [h] at h'
  exact h'

end TopComb.BruhatPoset
