module

public import TopComb.Index.GIndex
public import TopComb.Index.CarrierExtension
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

@[expose] public section

/-!
# Equivariant maps from free simplicial `G`-complexes

Let a group `G` act simplicially on a finite simplicial complex `K` so that no `g ≠ 1` maps a face
onto itself, and let `C` assign to every face `s` a set `C s` of a `G`-space `Y`, monotone in `s`,
with `g • C s ⊆ C (g • s)`, `C s` nonempty for a vertex `s`, and every map `Sⁿ → C s`
null-homotopic when `|s| = n + 2`. Then there is a `G`-map `h : |K| → Y` with `h p ∈ C (supp p)`
(`GIndex.exists_equivariant_carrier`). The map is built over the faces by increasing dimension
(`CarrierExtension`): on each `G`-orbit of faces it is extended over one representative `r` and
transported to the face `a • r` by `p ↦ a • h (a⁻¹ • p)`. The element `a` is unique because no
`g ≠ 1` fixes a face, which makes the transport well defined and equivariant.

With the constant carrier `Y` this is Lemma 6.2.2 of J. Matoušek, *Using the Borsuk–Ulam
Theorem*, for simplicial complexes (`GIndex.nonempty_equivariantMap_of_isConnBelow`): a free
finite simplicial `G`-complex of dimension at most `n` maps equivariantly to every
`(n - 1)`-connected `G`-space.

## References

* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Lemma 6.2.2.
-/

noncomputable section

open Set AbstractSimplicialComplex TopComb.CarrierExtension
open scoped Pointwise

namespace TopComb.GIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : AbstractSimplicialComplex ι}
variable {G : Type*} [Group G] [MulAction G ι]
variable [MulAction G K.Realization] [ContinuousConstSMul G K.Realization]
variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

omit [Fintype ι] [ContinuousConstSMul G K.Realization] [MulAction G Y] [ContinuousConstSMul G Y] in
theorem support_smul_of_val (hact : ∀ (g : G) (p : K.Realization),
    (g • p).1 = Finsupp.mapDomain (g • ·) p.1) (g : G) (p : K.Realization) :
    (g • p).1.support = g • p.1.support := by
  rw [hact, Finsupp.mapDomain_support_of_injective (MulAction.injective g)]
  rfl

omit [Fintype ι] [MulAction G Y] [ContinuousConstSMul G Y] [ContinuousConstSMul G K.Realization] in
theorem smul_mem_closedFace {s t : Finset ι} {g : G} {p : K.Realization}
    (hsupp : (g • p).1.support = g • p.1.support) (hp : p ∈ closedFace K s) (ht : g • s = t) :
    g • p ∈ closedFace K t := by
  change (g • p).1.support ⊆ t
  rw [hsupp, ← ht]
  exact Finset.smul_finset_subset_smul_finset hp

/-- The induction over the skeleta, for a group acting without fixed faces. -/
theorem exists_skel_group (hact : ∀ (g : G) (p : K.Realization),
      (g • p).1 = Finsupp.mapDomain (g • ·) p.1)
    (hK : ∀ (g : G), ∀ s ∈ K, g • s ∈ K)
    (htriv : ∀ (g : G), ∀ s ∈ K, g • s = s → g = 1) {C : Finset ι → Set Y}
    (hmono : ∀ s t, s ⊆ t → C s ⊆ C t)
    (h0 : ∀ s ∈ K, s.card = 1 → (C s).Nonempty)
    (hconn : ∀ s ∈ K, ∀ n, s.card = n + 2 → ∀ g : C(Examples.Sphere n, C s), g.Nullhomotopic)
    (hC : ∀ (g : G) s, ∀ y ∈ C s, g • y ∈ C (g • s)) (y₀ : Y) (k : ℕ) :
    ∃ h : K.Realization → Y, ContinuousOn h (skel K k) ∧
      (∀ p ∈ skel K k, h p ∈ C p.1.support) ∧ ∀ (g : G), ∀ p ∈ skel K k, h (g • p) = g • h p := by
  classical
  have hsupp := support_smul_of_val hact
  have hcard : ∀ (g : G) (s : Finset ι), (g • s).card = s.card := fun g s =>
    Finset.card_smul_finset g s
  have hskel : ∀ (g : G) (p : K.Realization) (m : ℕ), p ∈ skel K m → g • p ∈ skel K m :=
    fun g p m hp => by
      change (g • p).1.support.card ≤ m
      rw [hsupp, hcard]
      exact hp
  induction k with
  | zero =>
    refine ⟨fun _ => y₀, continuousOn_const, fun p hp => ?_, fun g p hp => ?_⟩ <;>
      exact absurd (Nat.le_zero.1 hp) (support_nonempty p).card_pos.ne'
  | succ k ih =>
  obtain ⟨h, hcont, hCh, heq⟩ := ih
  have hext : ∀ s ∈ K, s.card = k + 1 → ∃ F : K.Realization → Y,
      ContinuousOn F (closedFace K s) ∧ (∀ p ∈ closedFace K s, F p ∈ C s) ∧
        ∀ p, p.1.support ⊂ s → F p = h p := by
    intro s hs hc
    have hbd : ∀ p : K.Realization, p.1.support ⊂ s → p ∈ skel K k := fun p hp => by
      have := Finset.card_lt_card hp
      change p.1.support.card ≤ k
      omega
    rcases k with _ | n
    · exact exists_extension_vertex hc (h0 s hs hc) h
    · exact exists_extension_face hs hc (hconn s hs n hc) (hcont.mono fun p hp => hbd p hp)
        fun p hp => hmono _ _ hp.1 (hCh p (hbd p hp))
  have : Nonempty Y := ⟨y₀⟩
  choose! F hFc hFC hFh using hext
  -- a representative of each orbit of faces, and the element carrying it to the face
  let rep : Finset ι → Finset ι := fun s =>
    (Quotient.mk (MulAction.orbitRel G (Finset ι)) s).out
  have hrep_orbit : ∀ s, s ∈ MulAction.orbit G (rep s) := fun s =>
    MulAction.mem_orbit_symm.mp
      (MulAction.orbitRel_apply.mp (Quotient.mk_out (s := MulAction.orbitRel G (Finset ι)) s))
  have hrep_smul : ∀ (g : G) s, rep (g • s) = rep s := fun g s => by
    simp only [rep]
    congr 1
    exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit s g))
  choose a ha using fun s => MulAction.mem_orbit_iff.mp (hrep_orbit s)
  have hinv' : ∀ s, (a s)⁻¹ • s = rep s := fun s => by
    rw [inv_smul_eq_iff]
    exact (ha s).symm
  have hrepK : ∀ s ∈ K, rep s ∈ K := fun s hs => hinv' s ▸ hK _ s hs
  have ha_unique : ∀ s ∈ K, ∀ b : G, b • rep s = s → b = a s := fun s hs b hb => by
    have h1 : ((a s)⁻¹ * b) • rep s = rep s := by rw [mul_smul, hb, hinv']
    have h2 := htriv _ (rep s) (hrepK s hs) h1
    rw [inv_mul_eq_one] at h2
    exact h2.symm
  have hcard_rep : ∀ s, (rep s).card = s.card := fun s => by rw [← hinv', hcard]
  -- the transported extensions
  let F' : Finset ι → K.Realization → Y := fun s p => a s • F (rep s) ((a s)⁻¹ • p)
  have hF'face : ∀ s ∈ K, s.card = k + 1 → ContinuousOn (F' s) (closedFace K s) ∧
      (∀ p ∈ closedFace K s, F' s p ∈ C s) ∧ ∀ p, p.1.support ⊂ s → F' s p = h p := by
    intro s hs hc
    have hr := hrepK s hs
    have hrc : (rep s).card = k + 1 := (hcard_rep s).trans hc
    have hinv : (a s)⁻¹ • s = rep s := hinv' s
    have hmem : ∀ p ∈ closedFace K s, (a s)⁻¹ • p ∈ closedFace K (rep s) := fun p hp =>
      smul_mem_closedFace (hsupp _ _) hp hinv
    refine ⟨(continuous_const_smul (a s)).comp_continuousOn
      ((hFc _ hr hrc).comp (continuous_const_smul _).continuousOn hmem), fun p hp => ?_,
      fun p hp => ?_⟩
    · have h1 := hC (a s) _ _ (hFC _ hr hrc _ (hmem p hp))
      rwa [ha s] at h1
    · have hp' : ((a s)⁻¹ • p).1.support ⊂ rep s := by
        rw [hsupp, ← hinv]
        rw [Finset.smul_finset_def, Finset.smul_finset_def]
        exact (Finset.image_ssubset_image (MulAction.injective _)).mpr hp
      have hpk : p ∈ skel K k := by
        have := Finset.card_lt_card hp
        change p.1.support.card ≤ k
        omega
      change a s • F (rep s) ((a s)⁻¹ • p) = h p
      rw [hFh _ hr hrc _ hp', heq _ p hpk, smul_inv_smul]
  have hF'smul : ∀ s ∈ K, ∀ (g : G) (p : K.Realization), F' (g • s) (g • p) = g • F' s p := by
    intro s hs g p
    have hgs : g • s ∈ K := hK g s hs
    have hb : (g * a s) • rep (g • s) = g • s := by rw [hrep_smul, mul_smul, ha s]
    have hab : a (g • s) = g * a s := (ha_unique _ hgs _ hb).symm
    change a (g • s) • F (rep (g • s)) ((a (g • s))⁻¹ • g • p) = g • a s • F (rep s) _
    rw [hab, hrep_smul, mul_smul, mul_inv_rev, mul_smul, inv_smul_smul]
  let h' : K.Realization → Y := fun p =>
    if p.1.support.card = k + 1 then F' p.1.support p else h p
  have hlow : ∀ p : K.Realization, p.1.support.card ≤ k → h' p = h p := fun p hp => by
    simp only [h', show p.1.support.card ≠ k + 1 by omega, ↓reduceIte]
  have htop : ∀ p : K.Realization, p.1.support.card = k + 1 → h' p = F' p.1.support p :=
    fun p hp => by simp only [h', hp, ↓reduceIte]
  refine ⟨h', continuousOn_skel fun t ht htk => ?_, fun p hp => ?_, fun g p hp => ?_⟩
  · rcases Nat.lt_or_ge t.card (k + 1) with hlt | hge
    · refine (hcont.mono fun p hp => ?_).congr fun p hp => hlow p ?_
      · exact (Finset.card_le_card hp).trans (Nat.le_of_lt_succ hlt)
      · exact (Finset.card_le_card hp).trans (Nat.le_of_lt_succ hlt)
    · have htc : t.card = k + 1 := le_antisymm htk hge
      refine (hF'face t ht htc).1.congr fun p hp => ?_
      by_cases hpt : p.1.support = t
      · rw [htop p (hpt ▸ htc), hpt]
      · have hss : p.1.support ⊂ t := Finset.ssubset_iff_subset_ne.2 ⟨hp, hpt⟩
        have := Finset.card_lt_card hss
        rw [hlow p (by omega), (hF'face t ht htc).2.2 p hss]
  · change p.1.support.card ≤ k + 1 at hp
    rcases Nat.lt_or_ge p.1.support.card (k + 1) with hlt | hge
    · rw [hlow p (by omega)]
      exact hCh p (show p.1.support.card ≤ k by omega)
    · have hpc : p.1.support.card = k + 1 := le_antisymm hp hge
      rw [htop p hpc]
      exact (hF'face _ (support_mem K p) hpc).2.1 p (Finset.Subset.refl _)
  · change p.1.support.card ≤ k + 1 at hp
    have hgc : (g • p).1.support.card = p.1.support.card := by rw [hsupp, hcard]
    rcases Nat.lt_or_ge p.1.support.card (k + 1) with hlt | hge
    · rw [hlow p (by omega), hlow _ (by omega)]
      exact heq g p (show p.1.support.card ≤ k by omega)
    · have hpc : p.1.support.card = k + 1 := le_antisymm hp hge
      rw [htop p hpc, htop _ (hgc.trans hpc), hsupp]
      exact hF'smul _ (support_mem K p) g p

/-- **Equivariant maps with connected carriers, for a group.** Let `G` act on the vertices of a
finite simplicial complex `K`, simplicially (`g • s ∈ K` for faces `s`) and without fixed faces,
and on `|K|` by `(g • p) = g_* p`. Let `C` assign to every finite set of vertices a set of the
`G`-space `Y`, monotone, with `g • C s ⊆ C (g • s)`, `C s` nonempty for a vertex `s`, and every
map `Sⁿ → C s` null-homotopic when `s` is a face with `n + 2` vertices. Then there is a `G`-map
`h : |K| → Y` with `h p ∈ C (supp p)` for every point `p`. -/
theorem exists_equivariant_carrier (hact : ∀ (g : G) (p : K.Realization),
      (g • p).1 = Finsupp.mapDomain (g • ·) p.1)
    (hK : ∀ (g : G), ∀ s ∈ K, g • s ∈ K)
    (htriv : ∀ (g : G), ∀ s ∈ K, g • s = s → g = 1) {C : Finset ι → Set Y}
    (hmono : ∀ s t, s ⊆ t → C s ⊆ C t)
    (h0 : ∀ s ∈ K, s.card = 1 → (C s).Nonempty)
    (hconn : ∀ s ∈ K, ∀ n, s.card = n + 2 → ∀ g : C(Examples.Sphere n, C s), g.Nullhomotopic)
    (hC : ∀ (g : G) s, ∀ y ∈ C s, g • y ∈ C (g • s)) :
    ∃ h : EquivariantMap G K.Realization Y, ∀ p, h p ∈ C p.1.support := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨v⟩⟩
  · have : IsEmpty K.Realization := ⟨fun p => by
      obtain ⟨i, -⟩ := support_nonempty p
      exact hι.elim i⟩
    exact ⟨⟨⟨fun p => isEmptyElim p, continuous_of_discreteTopology⟩, fun _ p => isEmptyElim p⟩,
      fun p => isEmptyElim p⟩
  obtain ⟨y₀, -⟩ := h0 {v} (K.singleton_mem v) (Finset.card_singleton v)
  obtain ⟨h, hcont, hCh, heq⟩ :=
    exists_skel_group hact hK htriv hmono h0 hconn hC y₀ (Fintype.card ι)
  have huniv : skel K (Fintype.card ι) = univ :=
    eq_univ_of_forall fun p => Finset.card_le_univ _
  rw [huniv] at hcont
  exact ⟨⟨⟨h, continuousOn_univ.1 hcont⟩, fun g p => heq g p (huniv ▸ mem_univ p)⟩,
    fun p => hCh p (huniv ▸ mem_univ p)⟩

omit [Fintype ι] [DecidableEq ι] [MulAction G ι] [MulAction G K.Realization]
  [ContinuousConstSMul G K.Realization] [MulAction G Y] [ContinuousConstSMul G Y] in
/-- In an `(n - 1)`-connected space every map `Sᵐ → Y` with `m < n` is null-homotopic, also as a
map to `univ`. -/
theorem nullhomotopic_univ_of_isConnBelow {n m : ℕ} (hY : TopologicalSpace.IsConnBelow n Y)
    (hm : m < n) (g : C(Examples.Sphere m, (univ : Set Y))) : g.Nullhomotopic := by
  have hcb := (isConnBelow_iff_connectedBelow (by omega)).mp hY
  have h1 := ConnectedCover.null hcb hm ((Homeomorph.Set.univ Y : C((univ : Set Y), Y)).comp g)
  have h2 := h1.comp_right ((Homeomorph.Set.univ Y).symm : C(Y, (univ : Set Y)))
  convert h2 using 1
  ext x
  rfl

end TopComb.GIndex

namespace TopComb.GIndex

variable {G : Type*} [Group G] {V : Type*} [Finite V] (K : AbstractSimplicialComplex V)
  [MulAction G V] [K.IsSimplicialAction G]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- **Free simplicial `G`-complexes map to highly connected `G`-spaces.** Lemma 6.2.2 of
J. Matoušek, *Using the Borsuk–Ulam Theorem*, for simplicial complexes: if a group `G` acts
simplicially on a finite simplicial complex `K`, freely on `|K|`, and `dim K ≤ n`, then there is
a `G`-map from
`|K|` to every `(n - 1)`-connected `G`-space `Y` (`IsConnBelow n Y`; for `n = 0`, `Y` nonempty). -/
theorem nonempty_equivariantMap_of_isConnBelow
    (hfree : let _ := K.realizationMulAction G; IsFreeAction G K.Realization) {n : ℕ}
    (hdim : K.dimension ≤ (n : WithBot ℕ∞)) (hY : TopologicalSpace.IsConnBelow n Y) :
    let _ := K.realizationMulAction G
    Nonempty (EquivariantMap G K.Realization Y) := by
  intro _
  classical
  have := Fintype.ofFinite V
  have := K.continuousConstSMul_realization G
  have hmap : ∀ (g : G) (s : Finset V), s.map ⟨(g • ·), MulAction.injective g⟩ = g • s :=
    fun g s => by rw [Finset.map_eq_image]; rfl
  obtain ⟨h, -⟩ := exists_equivariant_carrier (K := K) (G := G) (C := fun _ => (univ : Set Y))
    (realizationMulAction_smul_val K)
    (fun g s hs => hmap g s ▸ IsSimplicialAction.smul_mem g hs)
    (fun g s hs h1 => IsSimplicialAction.eq_one_of_smul_face_eq_of_isFreeAction_realization
      hfree g hs ((hmap g s).trans h1))
    (fun _ _ _ => subset_rfl) (fun _ _ _ => ⟨hY.1.some, mem_univ _⟩)
    (fun s hs m hc g => by
      refine nullhomotopic_univ_of_isConnBelow hY ?_ g
      have := (dimension_le_iff.mp hdim) s hs
      have h2 : s.card - 1 ≤ n := by exact_mod_cast this
      omega)
    (fun _ _ _ _ => mem_univ _)
  exact ⟨h⟩

end TopComb.GIndex
