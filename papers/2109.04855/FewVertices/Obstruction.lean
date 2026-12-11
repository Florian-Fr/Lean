module

public import FewVertices.Defs
public import TopComb.Tverberg.Tverberg
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-! # Intersection obstructions for complexes on few vertices -/

noncomputable section

namespace FewVertices

open TopComb

/-- The topological Radon theorem (Theorem 7), with the two faces taken to be
exactly the supports of the points at which the map agrees. -/
theorem topological_radon {d : ℕ} (f : (Fin (d+2) → ℝ) → Point d)
    (hf : ContinuousOn f (Simplex (d+1))) :
    ∃ x ∈ Simplex (d+1), ∃ y ∈ Simplex (d+1), Disjoint (supp x) (supp y) ∧ f x = f y := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  obtain ⟨σ, _, disj, z, hit⟩ := topological_tverberg' (r := 2) (d := d) (N := d+1)
    Nat.prime_two.isPrimePow (by simp) (e ∘ f) (e.continuous.comp_continuousOn hf)
  obtain ⟨x, hx, hxeq⟩ := hit 0
  obtain ⟨y, hy, hyeq⟩ := hit 1
  exact ⟨x, hx.1, y, hy.1, (disj 0 1 (by decide)).mono hx.2 hy.2,
    e.injective (hxeq.trans hyeq.symm)⟩

/-- **Theorem 7**, stated for faces of the full simplex. -/
theorem thm7 {d : ℕ} (f : (Fin (d+2) → ℝ) → Point d) (hf : ContinuousOn f (Simplex (d+1))) :
    ∃ σ ∈ (Cx.full (d+1)).faces, ∃ τ ∈ (Cx.full (d+1)).faces,
      Disjoint σ τ ∧ (f '' face σ ∩ f '' face τ).Nonempty := by
  obtain ⟨x, hx, y, hy, disj, eq⟩ := topological_radon f hf
  exact ⟨supp x, supp_nonempty_of_mem_Simplex hx, supp y, supp_nonempty_of_mem_Simplex hy,
    disj, f x, ⟨x, mem_face_supp hx, rfl⟩, ⟨y, mem_face_supp hy, eq.symm⟩⟩

private theorem exists_euclidean_extension {N d : ℕ} {A : Set (Fin (N+1) → ℝ)}
    (hA : IsClosed A) {f : (Fin (N+1) → ℝ) → Point d} (hf : ContinuousOn f A) :
    ∃ F, Continuous F ∧ Set.EqOn F f A := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  obtain ⟨F, hF, hagree⟩ := exists_continuous_extension hA (e.continuous.comp_continuousOn hf)
  exact ⟨e.symm ∘ F, e.symm.continuous.comp hF, fun x hx => e.injective (by simpa using hagree hx)⟩

/-- Extend a sphere-valued map on a closed set into the closed ball, mapping
every point outside that set into the open ball. The denominator combines the
usual radial retraction with the distance to the prescribed set. -/
private theorem exists_interior_extension {N d : ℕ} {A : Set (Fin (N+1) → ℝ)} (hA : IsClosed A)
    {f : (Fin (N+1) → ℝ) → Point d} (hf : ContinuousOn f A)
    (hS : Set.MapsTo f A (Metric.sphere 0 1)) :
    ∃ g, Continuous g ∧ Set.EqOn g f A ∧ ∀ x ∉ A, ‖g x‖ < 1 := by
  rcases A.eq_empty_or_nonempty with rfl | ne
  · exact ⟨fun _ => 0, continuous_const, Set.eqOn_empty _ _, by simp⟩
  obtain ⟨F, hF, hagree⟩ := exists_euclidean_extension hA hf
  let weight (x : Fin (N+1) → ℝ) := max 1 ‖F x‖ + Metric.infDist x A
  have weight_pos (x) : 0 < weight x :=
    add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) Metric.infDist_nonneg
  have weight_cont : Continuous weight :=
    (continuous_const.max hF.norm).add (Metric.continuous_infDist_pt A)
  refine ⟨fun x => (weight x)⁻¹ • F x, (weight_cont.inv₀ fun x => (weight_pos x).ne').smul hF, ?_, ?_⟩
  · intro x hx
    have norm_one : ‖f x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hS hx
    simp [weight, hagree hx, norm_one, Metric.infDist_zero_of_mem hx]
  · intro x hx
    have bound : ‖F x‖ < weight x := lt_add_of_le_of_pos (le_max_right _ _) ((hA.notMem_iff_infDist_pos ne).mp hx)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (weight_pos x)), mul_comm, ← div_eq_mul_inv]
    exact (div_lt_one (weight_pos x)).mpr bound

private theorem contains_forbidden {N : ℕ} {F : Set (Finset (Fin (N+1)))} {s : Finset (Fin (N+1))}
    (hs : s.Nonempty) (hn : s ∉ (sigmaF F).faces) : ∃ t ∈ F, t ⊆ s := by
  by_contra! h
  exact hn ⟨hs, h⟩

private theorem both_faces_of_iff {N : ℕ} {F : Set (Finset (Fin (N+1)))} (hF : F.Intersecting)
    {s t : Finset (Fin (N+1))} (hs : s.Nonempty) (ht : t.Nonempty) (disj : Disjoint s t)
    (hiff : s ∈ (sigmaF F).faces ↔ t ∈ (sigmaF F).faces) :
    s ∈ (sigmaF F).faces ∧ t ∈ (sigmaF F).faces := by
  have left : s ∈ (sigmaF F).faces := by
    by_contra hn
    obtain ⟨a, ha, has⟩ := contains_forbidden hs hn
    obtain ⟨b, hb, hbt⟩ := contains_forbidden ht (hn ∘ hiff.mpr)
    exact hF ha hb (disj.mono has hbt)
  exact ⟨left, hiff.mp left⟩

/-- **Lemma 5.** For an intersecting family on d+3 vertices, any continuous
map of the forbidden-face complex into the d-sphere identifies points of two
disjoint faces. -/
theorem lemma5 {d : ℕ} (F : Set (Finset (Fin (d+3)))) (hF : F.Intersecting)
    (f : (Fin (d+3) → ℝ) → Point (d+1)) (hf : ContinuousOn f (sigmaF F).space)
    (hS : Set.MapsTo f (sigmaF F).space (Metric.sphere 0 1)) :
    ∃ σ ∈ (sigmaF F).faces, ∃ τ ∈ (sigmaF F).faces,
      Disjoint σ τ ∧ (f '' face σ ∩ f '' face τ).Nonempty := by
  let K := sigmaF F
  obtain ⟨g, hg, hagree, inside⟩ := exists_interior_extension K.isClosed_space hf hS
  obtain ⟨x, hx, y, hy, disj, eq⟩ := topological_radon g hg.continuousOn
  have norm_iff {z : Fin (d+3) → ℝ} (hz : z ∈ Simplex (d+2)) :
      ‖g z‖ = 1 ↔ supp z ∈ K.faces := by
    constructor
    · intro one
      by_contra hn
      exact (inside z fun h => hn h.2.2).ne one
    · intro face_mem
      have mem : z ∈ K.space := ⟨hz.1, hz.2, face_mem⟩
      rw [hagree mem]
      simpa only [Metric.mem_sphere, dist_zero_right] using hS mem
  have face_iff : supp x ∈ K.faces ↔ supp y ∈ K.faces := by rw [← norm_iff hx, eq, norm_iff hy]
  obtain ⟨left, right⟩ := both_faces_of_iff hF (supp_nonempty_of_mem_Simplex hx)
    (supp_nonempty_of_mem_Simplex hy) disj face_iff
  have xy : f x = f y := by
    rw [← hagree (show x ∈ K.space from ⟨hx.1, hx.2, left⟩), ← hagree (show y ∈ K.space from ⟨hy.1, hy.2, right⟩), eq]
  exact ⟨supp x, left, supp y, right, disj, f x, ⟨x, mem_face_supp hx, rfl⟩,
    ⟨y, mem_face_supp hy, xy.symm⟩⟩

/-- The forward implication of Theorem 1. -/
theorem not_embeds_of_intersecting {d : ℕ} {F : Set (Finset (Fin (d+3)))}
    (hF : F.Intersecting) : ¬ EmbedsInSphere (sigmaF F) d := by
  rintro ⟨f, hf, hS, inj⟩
  obtain ⟨σ, hσ, τ, hτ, disj, _, ⟨x, hx, heq⟩, y, hy, hyeq⟩ := lemma5 F hF f hf hS
  have eq := inj ((sigmaF F).face_subset_space hσ hx) ((sigmaF F).face_subset_space hτ hy) (heq.trans hyeq.symm)
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex hx.1
  exact Finset.disjoint_left.mp disj (hx.2 hv) (hy.2 (eq ▸ hv))

/-- The boundary of a (d+1)-simplex does not embed into ℝᵈ, also for d=0. -/
theorem not_embeds_boundary_euclid (d : ℕ) :
    ¬ EmbedsIn (sigmaF ({Finset.univ} : Set (Finset (Fin (d+2))))) d := by
  rintro ⟨f, hf, inj⟩
  let K := sigmaF ({Finset.univ} : Set (Finset (Fin (d+2))))
  obtain ⟨F, hF, hagree⟩ := exists_euclidean_extension K.isClosed_space hf
  obtain ⟨x, hx, y, hy, disj, eq⟩ := topological_radon F hF.continuousOn
  have on_boundary {u v : Fin (d+2) → ℝ} (hu : u ∈ Simplex (d+1)) (hv : v ∈ Simplex (d+1))
      (hd : Disjoint (supp u) (supp v)) : u ∈ K.space := by
    refine ⟨hu.1, hu.2, supp_nonempty_of_mem_Simplex hu, ?_⟩
    rintro _ ⟨rfl⟩ full
    obtain ⟨i, hi⟩ := supp_nonempty_of_mem_Simplex hv
    exact Finset.disjoint_left.mp hd (full (Finset.mem_univ i)) hi
  have xmem := on_boundary hx hy disj
  have ymem := on_boundary hy hx disj.symm
  have heq := inj xmem ymem ((hagree xmem).symm.trans (eq.trans (hagree ymem)))
  obtain ⟨i, hi⟩ := supp_nonempty_of_mem_Simplex hx
  exact Finset.disjoint_left.mp disj hi (heq ▸ hi)

/-- **Theorem 2 (van Kampen–Flores).** Continuity on the d-skeleton suffices
for two disjoint faces of the skeleton to have intersecting images. -/
theorem thm2 {d : ℕ} (f : (Fin (2*d+3) → ℝ) → Fin (2*d) → ℝ)
    (hf : ContinuousOn f ((Cx.full (2*d+2)).skel d).space) :
    ∃ σ ∈ ((Cx.full (2*d+2)).skel d).faces, ∃ τ ∈ ((Cx.full (2*d+2)).skel d).faces,
      Disjoint σ τ ∧ (f '' face σ ∩ f '' face τ).Nonempty := by
  let K := (Cx.full (2*d+2)).skel d
  obtain ⟨F, hF, hagree⟩ := exists_continuous_extension K.isClosed_space hf
  have vkf {D N : ℕ} (hD : D = d*2) (hN : N = (d*2+2)*(2-1))
      (g : (Fin (N+1) → ℝ) → Fin D → ℝ) (hg : ContinuousOn g (Simplex N)) :
      ∃ σ : Fin 2 → Finset (Fin (N+1)), DisjFaces (fun _ => d) σ ∧ ImagesMeet g σ := by
    subst D N
    obtain ⟨σ, dim, hit⟩ := van_kampen_flores (r := 2) (k := d) Nat.prime_two.isPrimePow g hg
    exact ⟨σ, by simpa only [Nat.reduceSub, Nat.mul_one] using dim, hit⟩
  obtain ⟨σ, ⟨dim, disj⟩, z, hit⟩ := vkf (Nat.mul_comm 2 d)
    (show 2*d+2 = (d*2+2)*(2-1) by simp [Nat.mul_comm d 2]) F hF.continuousOn
  have face_mem (i : Fin 2) : σ i ∈ K.faces := ⟨(dim i).1, (dim i).2⟩
  have hit_f (i : Fin 2) : z ∈ f '' face (σ i) := by
    obtain ⟨x, hx, eq⟩ := hit i
    exact ⟨x, hx, (hagree (K.face_subset_space (face_mem i) hx)).symm.trans eq⟩
  exact ⟨σ 0, face_mem 0, σ 1, face_mem 1, disj 0 1 (by decide), z, hit_f 0, hit_f 1⟩

/-- The full-simplex corollary of Theorem 2, obtained by restricting the map to the skeleton. -/
theorem thm2_full {d : ℕ} (f : (Fin (2*d+3) → ℝ) → Fin (2*d) → ℝ)
    (hf : ContinuousOn f (Simplex (2*d+2))) :
    ∃ σ ∈ ((Cx.full (2*d+2)).skel d).faces, ∃ τ ∈ ((Cx.full (2*d+2)).skel d).faces,
      Disjoint σ τ ∧ (f '' face σ ∩ f '' face τ).Nonempty :=
  thm2 f (hf.mono fun _ hx => ⟨hx.1, hx.2.1⟩)

private theorem exists_constraint {N : ℕ} (K : Cx N) :
    ∃ ρ : (Fin (N+1) → ℝ) → ℝ, Continuous ρ ∧ ∀ x, ρ x = 0 ↔ x ∈ K.space := by
  rcases K.space.eq_empty_or_nonempty with empty | nonempty
  · exact ⟨fun _ => 1, continuous_const, by simp [empty]⟩
  · exact ⟨fun x => Metric.infDist x K.space, Metric.continuous_infDist_pt _,
      fun _ => (K.isClosed_space.mem_iff_infDist_zero nonempty).symm⟩

/-- **Theorem 6 (Sarkaria).** A cover of the forbidden sets by k intersecting
color classes obstructs separation of the images of all disjoint faces in ℝᵈ.
In the Radon map, each class contributes its own continuous distance constraint. -/
theorem thm6 {d k : ℕ} (F : Set (Finset (Fin (d+k+2))))
    (C : Fin k → Set (Finset (Fin (d+k+2)))) (hC : ∀ i, (C i).Intersecting)
    (cover : F = ⋃ i, C i) (f : (Fin (d+k+2) → ℝ) → Point d)
    (hf : ContinuousOn f (sigmaF F).space) :
    ∃ σ ∈ (sigmaF F).faces, ∃ τ ∈ (sigmaF F).faces,
      Disjoint σ τ ∧ (f '' face σ ∩ f '' face τ).Nonempty := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  obtain ⟨g, hg, hagree⟩ := exists_continuous_extension (sigmaF F).isClosed_space
    (e.continuous.comp_continuousOn hf)
  choose ρ continuous_ρ zero_iff using fun i => exists_constraint (sigmaF (C i))
  let combined (x : Fin (d+k+2) → ℝ) := Fin.append (g x) (fun i => ρ i x)
  have hcont : Continuous combined := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [combined, Fin.append_left, Function.comp_def] using (continuous_apply j).comp hg
    · simpa only [combined, Fin.append_right] using continuous_ρ j
  let iso := EuclideanSpace.equiv (Fin (d+k)) ℝ
  obtain ⟨x, hx, y, hy, disj, eq⟩ :=
    topological_radon (iso.symm ∘ combined) (iso.symm.continuous.comp hcont).continuousOn
  have heq : combined x = combined y := iso.symm.injective eq
  have values : g x = g y := funext fun j => by
    simpa only [combined, Fin.append_left] using congrFun heq (Fin.castAdd k j)
  have faces (i : Fin k) : supp x ∈ (sigmaF (C i)).faces ∧ supp y ∈ (sigmaF (C i)).faces := by
    have match_ρ : ρ i x = ρ i y := by
      simpa only [combined, Fin.append_right] using congrFun heq (Fin.natAdd d i)
    have constraint_iff {z : Fin (d+k+2) → ℝ} (hz : z ∈ Simplex (d+k+1)) :
        ρ i z = 0 ↔ supp z ∈ (sigmaF (C i)).faces := by
      rw [zero_iff]
      exact ⟨fun h => h.2.2, fun h => ⟨hz.1, hz.2, h⟩⟩
    apply both_faces_of_iff (hC i) (supp_nonempty_of_mem_Simplex hx) (supp_nonempty_of_mem_Simplex hy) disj
    rw [← constraint_iff hx, match_ρ, constraint_iff hy]
  have total {s : Finset (Fin (d+k+2))} (hs : s.Nonempty) (good : ∀ i, s ∈ (sigmaF (C i)).faces) :
      s ∈ (sigmaF F).faces := by
    refine ⟨hs, fun t ht => ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cover ▸ ht)
    exact (good i).2 t hi
  have left := total (supp_nonempty_of_mem_Simplex hx) (fun i => (faces i).1)
  have right := total (supp_nonempty_of_mem_Simplex hy) (fun i => (faces i).2)
  have f_eq : f x = f y := e.injective ((hagree ⟨hx.1, hx.2, left⟩).symm.trans
    (values.trans (hagree ⟨hy.1, hy.2, right⟩)))
  exact ⟨supp x, left, supp y, right, disj, f x, ⟨x, mem_face_supp hx, rfl⟩,
    ⟨y, mem_face_supp hy, f_eq.symm⟩⟩

/-- The Kneser graph has one vertex per forbidden set and edges joining
distinct disjoint sets. -/
def kneserGraph {n : ℕ} (F : Set (Finset (Fin n))) : SimpleGraph F where
  Adj a b := a ≠ b ∧ Disjoint a.val b.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- For a family of nonempty sets, proper colorings of its Kneser graph
are equivalent to covers by intersecting color classes. -/
theorem colorable_iff_intersecting_cover {n k : ℕ} {F : Set (Finset (Fin n))} (hne : ∅ ∉ F) :
    (kneserGraph F).Colorable k ↔
      ∃ C : Fin k → Set (Finset (Fin n)), (∀ i, (C i).Intersecting) ∧ F = ⋃ i, C i := by
  classical
  constructor
  · rintro ⟨c⟩
    let C (i : Fin k) := {s | ∃ hs : s ∈ F, c ⟨s, hs⟩ = i}
    refine ⟨C, ?_, ?_⟩
    · rintro i s ⟨hs, cs⟩ t ⟨ht, ct⟩ disj
      have ne : s ≠ t := by
        rintro rfl
        have empty : s = ∅ := disjoint_self.mp disj
        exact hne (empty ▸ hs)
      exact c.valid (show (kneserGraph F).Adj ⟨s, hs⟩ ⟨t, ht⟩ from
        ⟨fun h => ne (congrArg Subtype.val h), disj⟩) (cs.trans ct.symm)
    · ext s
      constructor
      · intro hs
        exact Set.mem_iUnion.mpr ⟨c ⟨s, hs⟩, hs, rfl⟩
      · intro hs
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
        exact hi.choose
  · rintro ⟨C, intersecting, cover⟩
    have has (s : F) : ∃ i, s.val ∈ C i := Set.mem_iUnion.mp (cover ▸ s.property)
    choose color mem using has
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    intro a b adj same
    exact intersecting (color b) (same ▸ mem a) (mem b) adj.2

/-- The coloring form of Sarkaria's theorem for a loopless Kneser graph. -/
theorem thm6_colorable {d k : ℕ} (F : Set (Finset (Fin (d+k+2)))) (hne : ∅ ∉ F)
    (hc : (kneserGraph F).Colorable k) (f : (Fin (d+k+2) → ℝ) → Point d)
    (hf : ContinuousOn f (sigmaF F).space) :
    ∃ σ ∈ (sigmaF F).faces, ∃ τ ∈ (sigmaF F).faces,
      Disjoint σ τ ∧ (f '' face σ ∩ f '' face τ).Nonempty := by
  obtain ⟨C, hC, cover⟩ := (colorable_iff_intersecting_cover hne).mp hc
  exact thm6 F C hC cover f hf

/-- Sarkaria's bound using the chromatic number of the Kneser graph. -/
theorem thm6_chromatic {d k : ℕ} (F : Set (Finset (Fin (d+k+2)))) (hne : ∅ ∉ F)
    (hχ : (kneserGraph F).chromaticNumber ≤ k) (f : (Fin (d+k+2) → ℝ) → Point d)
    (hf : ContinuousOn f (sigmaF F).space) :
    ∃ σ ∈ (sigmaF F).faces, ∃ τ ∈ (sigmaF F).faces,
      Disjoint σ τ ∧ (f '' face σ ∩ f '' face τ).Nonempty :=
  thm6_colorable F hne (SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ) f hf

end FewVertices
