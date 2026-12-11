module

public import TopComb.Homotopy.Backport.SphereUnreducedSuspension
public import TopComb.Homotopy.Freudenthal.Basic
public import TauCeti.Topology.Homotopy.Extension.Collapse
public import TauCeti.Topology.Homotopy.Extension.Sphere
public import TauCeti.Topology.Homotopy.Extension.Prod
public import TauCeti.Topology.Homotopy.Extension.Cube
public import PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.FreeHomotopy
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-!
# The join-model (radial) suspension of sphere maps, and Freudenthal for it

The suspension the local theory uses (after the shear of the `r = 2` local theorems) is the **join
with the identity of `S⁰`**, i.e. the radial extension of a map `g : Sᵃ → Sᵇ`:

`Σg (2√(t(1−t)) x, 1 − 2t) = (2√(t(1−t)) g(x), 1 − 2t)`,

`TopComb.JoinSusp.radialSusp`, defined through Tau Ceti's homeomorphism `ΣᵤSᵏ ≃ₜ Sᵏ⁺¹` from the
unreduced suspension (backported, `TopComb.Homotopy.Backport.SphereUnreducedSuspension`). Iterating
it `p` times is the join with `S^{p−1}`, the suspension by `ℝᵖ`.

The Freudenthal theorem of `TopComb.Freudenthal` is about the **cube/reduced** suspension `E`
(`TauCeti.sphereSuspensionHom`). This file transfers it to the radial model:

* `TopComb.JoinSusp.radialSusp_surjective`: for `n ≥ 2` and `m + 1 ≤ 2n − 1`, every free homotopy
  class `S^{m+2} → S^{n+1}` is the class of `radialSusp g` for some `g : S^{m+1} → Sⁿ`;
* `TopComb.JoinSusp.radialSusp_injective`: for `m + 1 ≤ 2n − 2`, `radialSusp g ≃ radialSusp g'`
  implies `g ≃ g'`;
* `TopComb.JoinSusp.mk_radialSusp`: **the comparison lemma** (`equatorSuspension_eq_iterate` for
  one step): for a based `g`, the free class of `radialSusp g` is the image of
  the free class of the reduced suspension `Σ_σ g` (whose based class is `E[g]`,
  `toFreeSphere_sphereSuspensionHom`) under a fixed bijection `suspEquiv`.

## Proof of the comparison

The reduced suspension map `σ : Sᵏ × I → Sᵏ⁺¹` (`TauCeti.sphereSuspensionMap`) is constant on
`Sᵏ × {0}` and `Sᵏ × {1}`, so it descends to `collapse k : ΣᵤSᵏ → Sᵏ⁺¹`. This map collapses exactly
the arc `[e_last × I]` (`collapse_eq_collapse_iff`), which is contractible and has the homotopy
extension property (from that of `{e_last} × I ∪ Sᵏ × ∂I` in `Sᵏ × I`, Strøm, passed to the
quotient). So `collapse k` is a homotopy equivalence (Tau Ceti's `collapseHomotopyEquiv`,
Hatcher 0.17). For a based `g`, `collapse ∘ Σᵤg = Σ_σ g ∘ collapse`. Free classes are carried by
the homotopy equivalences `collapse` and `ΣᵤSᵏ ≃ₜ Sᵏ⁺¹` bijectively, which gives `suspEquiv`.
-/

noncomputable section

namespace TopComb.JoinSusp

open TauCeti Metric Set ContinuousMap Topology TopComb.Freudenthal
open scoped unitInterval Topology.Homotopy

/-! ### The collapse `ΣᵤSᵏ → Sᵏ⁺¹` -/

section Collapse

variable (k : ℕ)

/-- The locus `{e_last} × I ∪ Sᵏ × ∂I` collapsed by the reduced suspension map. -/
def L : Set (Sph k × I) :=
  ({sphereNorthPole k} : Set (Sph k)) ×ˢ (univ : Set I) ∪ (univ : Set (Sph k)) ×ˢ ({0, 1} : Set I)

theorem mem_L {p : Sph k × I} : p ∈ L k ↔ p.1 = sphereNorthPole k ∨ p.2 = 0 ∨ p.2 = 1 := by
  simp [L]

/-- The arc `[e_last × I]` of the unreduced suspension. -/
def arc : Set (UnreducedSuspension (Sph k)) := UnreducedSuspension.mk _ '' L k

theorem mk_mem_arc_iff {p : Sph k × I} : UnreducedSuspension.mk _ p ∈ arc k ↔ p ∈ L k := by
  refine ⟨fun ⟨q, hq, hqp⟩ => ?_, fun h => ⟨p, h, rfl⟩⟩
  obtain ⟨hs, hx⟩ := UnreducedSuspension.mk_eq_mk_iff.1 hqp
  rw [mem_L] at hq ⊢
  by_cases h0 : q.2 = 0
  · exact Or.inr (Or.inl (hs ▸ h0))
  by_cases h1 : q.2 = 1
  · exact Or.inr (Or.inr (hs ▸ h1))
  rcases hq with hq | hq | hq
  · exact Or.inl ((hx h0 h1).symm.trans hq)
  · exact absurd hq h0
  · exact absurd hq h1

theorem arc_eq_range : arc k = range fun t : I => UnreducedSuspension.mk _ (sphereNorthPole k, t) := by
  ext a
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, t⟩ := p
    rcases (mem_L k).1 hp with h | h | h
    · simp only at h
      subst h
      exact ⟨t, rfl⟩
    · simp only at h
      subst h
      exact ⟨0, UnreducedSuspension.mk_zero_eq _ _⟩
    · simp only at h
      subst h
      exact ⟨1, UnreducedSuspension.mk_one_eq _ _⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, (mem_L k).2 (Or.inl rfl), rfl⟩

variable [NeZero k]

/-- `σ` descends to the **collapse** `ΣᵤSᵏ → Sᵏ⁺¹`. -/
def collapse : C(UnreducedSuspension (Sph k), Sph (k + 1)) :=
  UnreducedSuspension.lift (sphereSuspensionMap k)
    (fun x x' => by rw [sphereSuspensionMap_zero, sphereSuspensionMap_zero])
    (fun x x' => by rw [sphereSuspensionMap_one, sphereSuspensionMap_one])

@[simp]
theorem collapse_mk (p : Sph k × I) :
    collapse k (UnreducedSuspension.mk _ p) = sphereSuspensionMap k p :=
  UnreducedSuspension.lift_mk _ _ _ p

theorem collapse_eq_collapse_iff {a b : UnreducedSuspension (Sph k)} :
    collapse k a = collapse k b ↔ a = b ∨ a ∈ arc k ∧ b ∈ arc k := by
  induction a using UnreducedSuspension.induction with | h p => ?_
  induction b using UnreducedSuspension.induction with | h q => ?_
  rw [collapse_mk, collapse_mk, sphereSuspensionMap_eq_sphereSuspensionMap_iff, mk_mem_arc_iff,
    mk_mem_arc_iff, mem_L, mem_L]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (h | h)
    · have := congrArg (collapse k) h
      rw [collapse_mk, collapse_mk, sphereSuspensionMap_eq_sphereSuspensionMap_iff] at this
      exact this
    · exact Or.inr h

instance : T2Space (UnreducedSuspension (Sph k)) :=
  (euclideanSphereUnreducedSuspensionHomeomorph k).symm.t2Space

theorem isQuotientMap_collapse : IsQuotientMap (collapse k) := by
  refine IsClosedMap.isQuotientMap (collapse k).continuous.isClosedMap (collapse k).continuous ?_
  intro y
  obtain ⟨p, hp⟩ := sphereSuspensionMap_surjective (n := k) y
  exact ⟨UnreducedSuspension.mk _ p, by rw [collapse_mk, hp]⟩

omit [NeZero k] in
theorem hasHomotopyExtensionProperty_arc : HasHomotopyExtensionProperty (arc k) := by
  have hL : HasHomotopyExtensionProperty (L k) :=
    (hasHomotopyExtensionProperty_singleton_sphere k (sphereNorthPole k)).prod_univ_union_univ_prod
      isClosed_singleton hasHomotopyExtensionProperty_zero_one (toFinite _).isClosed
  have hLc : IsClosed (L k) :=
    (isClosed_singleton.prod isClosed_univ).union (isClosed_univ.prod (toFinite _).isClosed)
  refine hL.image_of_isQuotientMap hLc UnreducedSuspension.isQuotientMap_mk fun p q hpq => ?_
  obtain ⟨hs, hx⟩ := UnreducedSuspension.mk_eq_mk_iff.1 hpq
  by_cases h0 : p.2 = 0
  · exact Or.inr ⟨(mem_L k).2 (Or.inr (Or.inl h0)), (mem_L k).2 (Or.inr (Or.inl (hs ▸ h0)))⟩
  by_cases h1 : p.2 = 1
  · exact Or.inr ⟨(mem_L k).2 (Or.inr (Or.inr h1)), (mem_L k).2 (Or.inr (Or.inr (hs ▸ h1)))⟩
  exact Or.inl (Prod.ext (hx h0 h1) hs)

instance contractibleSpace_arc : ContractibleSpace (arc k) := by
  have hinj : Function.Injective fun t : I => UnreducedSuspension.mk _ (sphereNorthPole k, t) :=
    fun s t h => (UnreducedSuspension.mk_eq_mk_iff.1 h).1
  have hmem : ∀ t : I, UnreducedSuspension.mk _ (sphereNorthPole k, t) ∈ arc k := fun t => by
    rw [arc_eq_range]
    exact mem_range_self t
  let f : C(I, arc k) := ⟨fun t => ⟨_, hmem t⟩, by fun_prop⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun s t h => hinj (congrArg Subtype.val h), fun a => ?_⟩
    have ha : (a : UnreducedSuspension (Sph k)) ∈
        range fun t : I => UnreducedSuspension.mk _ (sphereNorthPole k, t) := by
      rw [← arc_eq_range]
      exact a.2
    obtain ⟨t, ht⟩ := ha
    exact ⟨t, Subtype.ext ht⟩
  have : T2Space (arc k) := inferInstance
  let e : I ≃ₜ arc k := f.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact e.symm.contractibleSpace

/-- **The collapse `ΣᵤSᵏ → Sᵏ⁺¹` is a homotopy equivalence** (Hatcher, Prop 0.17). -/
def collapseHomotopyEquiv : UnreducedSuspension (Sph k) ≃ₕ Sph (k + 1) :=
  haveI := contractibleSpace_arc k
  HasHomotopyExtensionProperty.collapseHomotopyEquiv (A := arc k) (q := collapse k)
    (hasHomotopyExtensionProperty_arc k) (isQuotientMap_collapse k)
    fun _ _ => collapse_eq_collapse_iff k

@[simp]
theorem collapseHomotopyEquiv_toFun : (collapseHomotopyEquiv k).toFun = collapse k := by
  have := contractibleSpace_arc k
  exact ContinuousMap.ext fun x =>
    HasHomotopyExtensionProperty.collapseHomotopyEquiv_apply (A := arc k) (q := collapse k)
      (hasHomotopyExtensionProperty_arc k) (isQuotientMap_collapse k)
      (fun _ _ => collapse_eq_collapse_iff k) x

end Collapse

/-! ### The two suspensions of a map -/

section Susp

variable {a b : ℕ}

/-- **The radial (join-model) suspension** of `g : Sᵃ → Sᵇ`: `[x, t] ↦ [g x, t]` through
`ΣᵤSᵏ ≃ₜ Sᵏ⁺¹`, i.e. `(2√(t(1−t)) x, 1 − 2t) ↦ (2√(t(1−t)) g(x), 1 − 2t)`. -/
def radialSusp (g : C(Sph a, Sph b)) : C(Sph (a + 1), Sph (b + 1)) :=
  ((euclideanSphereUnreducedSuspensionHomeomorph b : C(_, _)).comp
    (UnreducedSuspension.map g)).comp
    ((euclideanSphereUnreducedSuspensionHomeomorph a).symm : C(_, _))

/-- The radial suspension in coordinates `[x, t]`. -/
theorem radialSusp_apply (g : C(Sph a, Sph b)) (x : Sph a) (t : I) :
    radialSusp g (euclideanSphereUnreducedSuspensionHomeomorph a (UnreducedSuspension.mk _ (x, t))) =
      euclideanSphereUnreducedSuspensionHomeomorph b (UnreducedSuspension.mk _ (g x, t)) := by
  simp [radialSusp]

/-- `Σᵤ` of a homotopy. -/
def mapHomotopy {g g' : C(Sph a, Sph b)} (F : g.Homotopy g') :
    (UnreducedSuspension.map g).Homotopy (UnreducedSuspension.map g') where
  toFun p := UnreducedSuspension.map (F.curry p.1) p.2
  continuous_toFun := by
    refine UnreducedSuspension.isQuotientMap_mk.continuous_lift_prod_right ?_
    exact Continuous.congr (f := fun q : I × (Sph a × I) =>
      UnreducedSuspension.mk _ (F (q.1, q.2.1), q.2.2)) (by fun_prop)
      (fun q => by
        obtain ⟨t, x, u⟩ := q
        rw [UnreducedSuspension.map_mk]
        rfl)
  map_zero_left z := by
    induction z using UnreducedSuspension.induction with | h p => simp
  map_one_left z := by
    induction z using UnreducedSuspension.induction with | h p => simp

/-- The radial suspension respects homotopy. -/
theorem radialSusp_homotopic {g g' : C(Sph a, Sph b)} (h : g.Homotopic g') :
    (radialSusp g).Homotopic (radialSusp g') := by
  obtain ⟨F⟩ := h
  exact ((Homotopic.refl _).comp ⟨mapHomotopy F⟩).comp (Homotopic.refl _)

variable [NeZero a] [NeZero b]

/-- The reduced (cube) suspension `Σ_σ g` of a based map: `σ(x, t) ↦ σ(g x, t)`. -/
def sigmaSusp (g : C(Sph a, Sph b)) (hg : g (sphereNorthPole a) = sphereNorthPole b) :
    C(Sph (a + 1), Sph (b + 1)) :=
  (isQuotientMap_collapse a).lift ((collapse b).comp (UnreducedSuspension.map g)) fun z z' h => by
    rcases (collapse_eq_collapse_iff a).1 h with rfl | ⟨hz, hz'⟩
    · rfl
    · refine (collapse_eq_collapse_iff b).2 (Or.inr ⟨?_, ?_⟩)
      all_goals
        first
        | (obtain ⟨p, hp, rfl⟩ := hz
           rw [UnreducedSuspension.map_mk, mk_mem_arc_iff]
           rcases (mem_L a).1 hp with h | h | h
           · exact (mem_L b).2 (Or.inl (by simp [h, hg]))
           · exact (mem_L b).2 (Or.inr (Or.inl h))
           · exact (mem_L b).2 (Or.inr (Or.inr h)))
        | (obtain ⟨p, hp, rfl⟩ := hz'
           rw [UnreducedSuspension.map_mk, mk_mem_arc_iff]
           rcases (mem_L a).1 hp with h | h | h
           · exact (mem_L b).2 (Or.inl (by simp [h, hg]))
           · exact (mem_L b).2 (Or.inr (Or.inl h))
           · exact (mem_L b).2 (Or.inr (Or.inr h)))

theorem sigmaSusp_comp_collapse (g : C(Sph a, Sph b)) (hg) :
    (sigmaSusp g hg).comp (collapse a) = (collapse b).comp (UnreducedSuspension.map g) :=
  IsQuotientMap.lift_comp _ _ _

theorem sigmaSusp_apply (g : C(Sph a, Sph b)) (hg) (x : Sph a) (t : I) :
    sigmaSusp g hg (sphereSuspensionMap a (x, t)) = sphereSuspensionMap b (g x, t) := by
  have := congrArg (fun F => F (UnreducedSuspension.mk _ (x, t))) (sigmaSusp_comp_collapse g hg)
  simpa using this

theorem sigmaSusp_northPole (g : C(Sph a, Sph b)) (hg) :
    sigmaSusp g hg (sphereNorthPole (a + 1)) = sphereNorthPole (b + 1) := by
  rw [← sphereSuspensionMap_one (n := a) (sphereNorthPole a), sigmaSusp_apply,
    sphereSuspensionMap_one]

/-! ### The comparison bijection -/

variable (a b) in
/-- The bijection of free classes carrying `[Σ_σ g]` to `[radialSusp g]`. -/
def suspEquiv :
    FreeHomotopySet (Sph (a + 1)) (Sph (b + 1)) ≃ FreeHomotopySet (Sph (a + 1)) (Sph (b + 1)) :=
  ((collapseHomotopyEquiv a).freeHomotopySetCongr (collapseHomotopyEquiv b)).symm.trans
    ((euclideanSphereUnreducedSuspensionHomeomorph a).toHomotopyEquiv.freeHomotopySetCongr
      (euclideanSphereUnreducedSuspensionHomeomorph b).toHomotopyEquiv)

/-- **Comparison of the two suspensions** (`equatorSuspension_eq_iterate`, one step):
`[radialSusp g] = suspEquiv [Σ_σ g]` in free homotopy classes. -/
theorem mk_radialSusp (g : C(Sph a, Sph b)) (hg) :
    FreeHomotopySet.mk (radialSusp g) = suspEquiv a b (FreeHomotopySet.mk (sigmaSusp g hg)) := by
  have h1 : ((collapseHomotopyEquiv a).freeHomotopySetCongr (collapseHomotopyEquiv b))
      (FreeHomotopySet.mk (UnreducedSuspension.map g)) = FreeHomotopySet.mk (sigmaSusp g hg) := by
    rw [HomotopyEquiv.freeHomotopySetCongr_mk, FreeHomotopySet.mk_eq_mk_iff,
      collapseHomotopyEquiv_toFun, ← ContinuousMap.comp_assoc, ← sigmaSusp_comp_collapse g hg,
      ContinuousMap.comp_assoc]
    have h := (collapseHomotopyEquiv a).right_inv
    rw [collapseHomotopyEquiv_toFun] at h
    have : (sigmaSusp g hg).comp (ContinuousMap.id _) = sigmaSusp g hg := rfl
    exact this ▸ (Homotopic.refl (sigmaSusp g hg)).comp h
  rw [suspEquiv, Equiv.trans_apply, ← h1, Equiv.symm_apply_apply,
    HomotopyEquiv.freeHomotopySetCongr_mk]
  rfl

end Susp

/-! ### Free classes of sphere maps -/

section Free

variable {m n : ℕ} [NeZero n]

/-- The based class `E[p]` is the free class of the reduced suspension of `toSphere p`. -/
theorem toFreeSphere_sphereSuspensionHom (p : Ω^ (Fin (m + 1)) (Sph n) (sphereNorthPole n)) :
    HomotopyGroup.toFreeSphere (sphereSuspensionHom n m ⟦p⟧) =
      FreeHomotopySet.mk (sigmaSusp (GenLoop.toSphere p) (GenLoop.toSphere_sphereNorthPole p)) := by
  set g := GenLoop.toSphere p
  set s := sigmaSusp g (GenLoop.toSphere_sphereNorthPole p)
  let q := (GenLoop.sphereEquiv (m + 2) (Sph (n + 1)) (sphereNorthPole (n + 1))).symm
    ⟨s, sigmaSusp_northPole g _⟩
  have hq : ∀ t, q t = sphereSuspensionMap n (p (Fin.init t), t (Fin.last (m + 1))) := by
    intro t
    rw [GenLoop.sphereEquiv_symm_apply_apply]
    change s (cubeToSphere (m + 2) t) = _
    have hc : cubeToSphere (m + 2) t =
        sphereSuspensionMap (m + 1) (cubeToSphere (m + 1) (Fin.init t), t (Fin.last (m + 1))) := by
      rw [sphereSuspensionMap_cubeToSphere, Fin.snoc_init_self]
    rw [hc, sigmaSusp_apply, GenLoop.toSphere_cubeToSphere]
  rw [sphereSuspensionHom_mk p q hq, HomotopyGroup.toFreeSphere_mk]
  congr 1
  have := congrArg Subtype.val
    ((GenLoop.sphereEquiv (m + 2) (Sph (n + 1)) (sphereNorthPole (n + 1))).apply_symm_apply
      ⟨s, sigmaSusp_northPole g _⟩)
  rwa [GenLoop.coe_sphereEquiv_apply] at this

omit [NeZero n] in
/-- For `n ≥ 2`, `π_{k}(Sⁿ) → [Sᵏ, Sⁿ]` is a bijection. -/
theorem bijective_toFreeSphere_sph {k : ℕ} [NeZero k] (hn : 2 ≤ n) :
    Function.Bijective (HomotopyGroup.toFreeSphere (n := k) (X := Sph n) (x₀ := sphereNorthPole n)) := by
  have := simplyConnectedSpace_sph hn
  exact HomotopyGroup.bijective_toFreeSphere_iff_isNSimpleAt.2
    ((TopologicalSpace.isHomotopySimple_of_simplyConnectedSpace).isNSimple k |>.isNSimpleAt _)

/-- **Freudenthal for the radial suspension, surjectivity**: for `n ≥ 2` and `m + 1 ≤ 2n − 1`,
every map `S^{m+2} → S^{n+1}` is homotopic to the radial suspension of a map `S^{m+1} → Sⁿ`. -/
theorem radialSusp_surjective (hn : 2 ≤ n) (hm : m + 1 ≤ 2 * n - 1)
    (c : C(Sph (m + 2), Sph (n + 1))) : ∃ g : C(Sph (m + 1), Sph n), (radialSusp g).Homotopic c := by
  obtain ⟨y, hy⟩ := (bijective_toFreeSphere_sph (k := m + 2) (n := n + 1) (by omega)).2
    ((suspEquiv (m + 1) n).symm (FreeHomotopySet.mk c))
  obtain ⟨x, rfl⟩ := sphereSuspensionHom_surjective hn hm y
  induction x using Quotient.inductionOn with | h p => ?_
  refine ⟨GenLoop.toSphere p, FreeHomotopySet.mk_eq_mk_iff.1 ?_⟩
  rw [mk_radialSusp _ (GenLoop.toSphere_sphereNorthPole p), ← toFreeSphere_sphereSuspensionHom]
  change HomotopyGroup.toFreeSphere (sphereSuspensionHom n m ⟦p⟧) = _ at hy
  rw [hy, Equiv.apply_symm_apply]

omit [NeZero n] in
/-- Every map `S^{m+1} → Sⁿ` (`n ≥ 2`) is homotopic to `toSphere p` for a generalized loop `p`. -/
theorem exists_toSphere_homotopic (hn : 2 ≤ n) (g : C(Sph (m + 1), Sph n)) :
    ∃ p : Ω^ (Fin (m + 1)) (Sph n) (sphereNorthPole n), (GenLoop.toSphere p).Homotopic g := by
  obtain ⟨x, hx⟩ := (bijective_toFreeSphere_sph (k := m + 1) hn).2 (FreeHomotopySet.mk g)
  induction x using Quotient.inductionOn with | h p => ?_
  exact ⟨p, FreeHomotopySet.mk_eq_mk_iff.1 hx⟩

/-- **Freudenthal for the radial suspension, injectivity**: for `n ≥ 2` and `m + 1 ≤ 2n − 2`,
`radialSusp g ≃ radialSusp g'` implies `g ≃ g'`. -/
theorem radialSusp_injective (hn : 2 ≤ n) (hm : m + 1 ≤ 2 * n - 2) {g g' : C(Sph (m + 1), Sph n)}
    (h : (radialSusp g).Homotopic (radialSusp g')) : g.Homotopic g' := by
  obtain ⟨p, hp⟩ := exists_toSphere_homotopic hn g
  obtain ⟨p', hp'⟩ := exists_toSphere_homotopic hn g'
  have hb := bijective_toFreeSphere_sph (k := m + 2) (n := n + 1) (by omega)
  have hE : sphereSuspensionHom n m ⟦p⟧ = sphereSuspensionHom n m ⟦p'⟧ := by
    apply hb.1
    rw [toFreeSphere_sphereSuspensionHom, toFreeSphere_sphereSuspensionHom]
    apply (suspEquiv (m + 1) n).injective
    rw [← mk_radialSusp, ← mk_radialSusp, FreeHomotopySet.mk_eq_mk_iff]
    exact (radialSusp_homotopic hp).trans (h.trans (radialSusp_homotopic hp'.symm))
  have hx := sphereSuspensionHom_injective hn hm hE
  have := congrArg HomotopyGroup.toFreeSphere hx
  rw [HomotopyGroup.toFreeSphere_mk, HomotopyGroup.toFreeSphere_mk,
    FreeHomotopySet.mk_eq_mk_iff] at this
  exact hp.symm.trans (this.trans hp')

/-! ### Iterates: the suspension by `ℝᵈ` -/

/-- The `d`-fold radial suspension `Σ^{ℝᵈ}` (the join with `S^{d−1}`):
`C(S^{m+1}, Sⁿ) → C(S^{m+d+1}, S^{n+d})`. -/
def radialSuspIter (m n : ℕ) : (d : ℕ) → C(Sph (m + 1), Sph n) → C(Sph (m + d + 1), Sph (n + d))
  | 0, g => g
  | d + 1, g => radialSusp (radialSuspIter m n d g)

omit [NeZero n] in
theorem radialSuspIter_homotopic {d : ℕ} {g g' : C(Sph (m + 1), Sph n)} (h : g.Homotopic g') :
    (radialSuspIter m n d g).Homotopic (radialSuspIter m n d g') := by
  induction d with
  | zero => exact h
  | succ d ih => exact radialSusp_homotopic ih

omit [NeZero n] in
/-- **Iterated Freudenthal for the radial suspension, surjectivity**: for `n ≥ 2` and
`m + 1 ≤ 2n − 1`, every map `S^{m+d+1} → S^{n+d}` is homotopic to `Σ^{ℝᵈ} g`. -/
theorem radialSuspIter_surjective (hn : 2 ≤ n) (hm : m + 1 ≤ 2 * n - 1) (d : ℕ)
    (c : C(Sph (m + d + 1), Sph (n + d))) :
    ∃ g : C(Sph (m + 1), Sph n), (radialSuspIter m n d g).Homotopic c := by
  induction d with
  | zero => exact ⟨c, Homotopic.refl c⟩
  | succ d ih =>
    have : NeZero (n + d) := ⟨by omega⟩
    obtain ⟨g', hg'⟩ := radialSusp_surjective (m := m + d) (n := n + d) (by omega) (by omega) c
    obtain ⟨g, hg⟩ := ih g'
    exact ⟨g, (radialSusp_homotopic hg).trans hg'⟩

omit [NeZero n] in
/-- **Iterated Freudenthal for the radial suspension, injectivity**: for `n ≥ 2` and
`m + 1 ≤ 2n − 2`, `Σ^{ℝᵈ} g ≃ Σ^{ℝᵈ} g'` implies `g ≃ g'`. -/
theorem radialSuspIter_injective (hn : 2 ≤ n) (hm : m + 1 ≤ 2 * n - 2) (d : ℕ)
    {g g' : C(Sph (m + 1), Sph n)} (h : (radialSuspIter m n d g).Homotopic (radialSuspIter m n d g')) :
    g.Homotopic g' := by
  induction d with
  | zero => exact h
  | succ d ih =>
    have : NeZero (n + d) := ⟨by omega⟩
    exact ih (radialSusp_injective (m := m + d) (n := n + d) (by omega) (by omega) h)

end Free

end TopComb.JoinSusp
