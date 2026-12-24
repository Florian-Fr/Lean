module

public import TopComb.GCW.Lifting
public import TopComb.Mackey.OrdinaryTheoryLie.Coefficients

/-!
# Disks over disjoint unions of orbits

For a `G`-space `Y` let `Dⁿ × Y` carry the action of `G` on `Y`.

* `GTopPair.diskPair n Y`: the pair `(Dⁿ, S^{n-1}) × Y`;
* `GTopPair.diskPairZeroIso`, `GTopPair.diskPairSuccIso`: `D⁰ × Y ≅ Y` and
  `(D^{n+1}, Sⁿ) × Y ≅ Σ((Dⁿ, S^{n-1}) × Y)`, where `Σ` is the suspension of pairs;
* `GHomologyTheory.subsingleton_diskPair`: if `h_q(Y) = 0` for `q ≠ 0`, then
  `h_q((Dⁿ, S^{n-1}) × Y) = 0` for `q ≠ n`;
* `TheorySpan.isAdditiveGraph_diskPair`: if a correspondence of homology theories is a graph on `Y`
  in degree `0`, it is one on `(Dⁿ, S^{n-1}) × Y` in degree `n`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function unitInterval

namespace TopComb

universe u v w x

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The product `Dⁿ × Y`, on which `G` acts through `Y`. -/
def DiskProd (n : ℕ) (Y : Type u) : Type u := CubeDisk n × Y

namespace DiskProd

variable {n : ℕ} {Y : Type u}

instance [TopologicalSpace Y] : TopologicalSpace (DiskProd n Y) :=
  inferInstanceAs (TopologicalSpace (CubeDisk n × Y))

instance [MulAction G Y] : MulAction G (DiskProd n Y) where
  smul g p := (p.1, g • p.2)
  one_smul p := Prod.ext rfl (one_smul G p.2)
  mul_smul g g' p := Prod.ext rfl (mul_smul g g' p.2)

variable [TopologicalSpace Y]

theorem continuous_fst : Continuous fun p : DiskProd n Y => p.1 := _root_.continuous_fst

theorem continuous_snd : Continuous fun p : DiskProd n Y => p.2 := _root_.continuous_snd

instance [MulAction G Y] [ContinuousSMul G Y] : ContinuousSMul G (DiskProd n Y) :=
  ⟨(continuous_fst.comp _root_.continuous_snd).prodMk
    (_root_.continuous_fst.smul (continuous_snd.comp _root_.continuous_snd))⟩

end DiskProd

namespace GTopPair

variable (n : ℕ) (Y : Type u) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- The pair `(Dⁿ, S^{n-1}) × Y`. -/
abbrev diskPair : GTopPair G where
  carrier := DiskProd n Y
  sub := ⟨{p | p.1 ∈ CubeDisk.boundary n}, fun _ _ hp => hp⟩

variable {Y} in
/-- The map `(Dⁿ, S^{n-1}) × Y → (Dⁿ, S^{n-1}) × Y'` induced by a `G`-map `Y → Y'`. -/
abbrev diskPairMap {Y' : Type u} [TopologicalSpace Y'] [MulAction G Y'] [ContinuousSMul G Y']
    (f : EquivariantMap G Y Y') : (diskPair n Y : GTopPair G) ⟶ diskPair n Y' where
  toMap :=
    { toFun := fun p => (p.1, f p.2)
      continuous_toFun := DiskProd.continuous_fst.prodMk
        (f.continuous.comp DiskProd.continuous_snd)
      map_smul' := fun g p => Prod.ext rfl (f.map_smul g p.2) }
  mapsTo _ hp := hp

/-- `D⁰ × Y ≅ Y`. -/
def diskPairZeroIso : (ofSpace Y : GTopPair G) ≅ diskPair 0 Y where
  hom := ⟨⟨⟨fun y => (CubeDisk.center 0, y), Continuous.prodMk continuous_const continuous_id⟩,
    fun _ _ => rfl⟩, fun _ h => h.elim⟩
  inv := ⟨⟨⟨fun p => p.2, DiskProd.continuous_snd⟩, fun _ _ => rfl⟩, fun p hp => by
    have h1 : ‖(p.1 : Fin 0 → ℝ)‖ = 1 := hp
    rw [CubeDisk.norm_eq_zero] at h1
    exact (zero_ne_one h1).elim⟩
  hom_inv_id := rfl
  inv_hom_id := hom_ext fun _ => Prod.ext (Subsingleton.elim _ _) rfl

/-- `(D^{n+1}, Sⁿ) × Y` is the suspension of the pair `(Dⁿ, S^{n-1}) × Y`. -/
def diskPairSuccIso : (diskPair (n + 1) Y : GTopPair G) ≅ suspend (diskPair n Y) where
  hom := ⟨⟨⟨fun p => ((cubeSuccHomeomorph n p.1).1, ((cubeSuccHomeomorph n p.1).2, p.2)), by
      have h1 := (cubeSuccHomeomorph n).continuous.comp (DiskProd.continuous_fst (Y := Y))
      exact h1.fst.prodMk (h1.snd.prodMk DiskProd.continuous_snd)⟩, fun _ _ => rfl⟩,
    fun p hp => (or_assoc).2 ((cubeSuccHomeomorph_mem_iff p.1).2 hp)⟩
  inv := ⟨⟨⟨fun p => ((cubeSuccHomeomorph n).symm (p.1, p.2.1), p.2.2), by
      have h2 : Continuous fun p : GCyl (DiskProd n Y) => p.2 := continuous_snd
      exact ((cubeSuccHomeomorph n).symm.continuous.comp (continuous_fst.prodMk
        (DiskProd.continuous_fst.comp h2))).prodMk (DiskProd.continuous_snd.comp h2)⟩,
        fun _ _ => rfl⟩,
    fun p hp => (cubeSuccHomeomorph_mem_iff _).1
      ((congrArg (· ∈ cubeSuccBoundary n) ((cubeSuccHomeomorph n).apply_symm_apply
        (p.1, p.2.1))).mpr ((or_assoc).1 hp))⟩
  hom_inv_id := hom_ext fun p =>
    Prod.ext ((cubeSuccHomeomorph n).symm_apply_apply p.1) rfl
  inv_hom_id := hom_ext fun p => by
    obtain ⟨t, x, y⟩ := p
    have h := (cubeSuccHomeomorph n).apply_symm_apply (t, x)
    exact Prod.ext (congrArg (fun q : I × CubeDisk n => q.1) h)
      (Prod.ext (congrArg (fun q : I × CubeDisk n => q.2) h) rfl)

end GTopPair

open GTopPair

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- If `h_q(Y) = 0` for `q ≠ 0`, then `h_q((Dⁿ, S^{n-1}) × Y) = 0` for `q ≠ n`. -/
theorem GHomologyTheory.subsingleton_diskPair (h : GHomologyTheory.{v} G)
    (hY : ∀ q ≠ 0, Subsingleton ((h.h q).obj (ofSpace Y))) (n : ℕ) :
    ∀ q : ℤ, q ≠ n → Subsingleton ((h.h q).obj (diskPair n Y)) := by
  induction n with
  | zero =>
    intro q hq
    have := hY q hq
    exact (h.bijective_map_iso q (diskPairZeroIso Y)).2.subsingleton
  | succ n ih =>
    intro q hq
    obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
    have := ih q fun h => hq (by rw [h]; rfl)
    have := (h.suspension (diskPair n Y) q).symm.surjective.subsingleton
    exact (h.bijective_map_iso (q + 1) (diskPairSuccIso n Y)).1.subsingleton

/-- If the correspondence of a span of homology theories is a graph on `Y` in degree `0`, it is a
graph on `(Dⁿ, S^{n-1}) × Y` in degree `n`. -/
theorem TheorySpan.isAdditiveGraph_diskPair {h k : GHomologyTheory.{v} G}
    (S : TheorySpan.{u, v, w, x} h k)
    (hY : IsAdditiveGraph (S.relation 0 (ofSpace Y : GTopPair G))) (n : ℕ) :
    IsAdditiveGraph (S.relation n (diskPair n Y : GTopPair G)) := by
  induction n with
  | zero =>
    exact (S.isAdditiveGraph_iff_of_bijective (diskPairZeroIso Y).hom
      (h.bijective_map_iso 0 _) (k.bijective_map_iso 0 _)
      fun i => (S.L i).bijective_map_iso 0 _).1 hY
  | succ n ih =>
    exact (S.isAdditiveGraph_iff_of_bijective (q := (n : ℤ) + 1) (diskPairSuccIso n Y).hom
      (h.bijective_map_iso _ _) (k.bijective_map_iso _ _)
      fun i => (S.L i).bijective_map_iso _ _).2 (S.isAdditiveGraph_suspend_iff.2 ih)

end TopComb
