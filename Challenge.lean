module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Smooth local isometric embeddings

Existence in Theorem 1.1 of Yang and Wang, *Smooth Local Isometric and Conformal
Embeddings in Optimal Dimension* (https://hexagonmath.org/2610.00378v4).

The first statement takes a metric on M. The second allows the metric to be
defined only on an open neighborhood W of p. In each case the differential of
the inclusion transports tangent vectors from U to the domain of the metric.
The two proof holes specify the targets for Lean's Comparator.
-/

public section

open scoped ContDiff Manifold
open Bundle TopologicalSpace

namespace JanetCartanVerification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option warningAsError false in
theorem exists_local_isometric_embedding
    (hn : 5 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (p : M) :
    let n := Module.finrank ℝ E
    let F := EuclideanSpace ℝ (Fin (n * (n + 1) / 2))
    ∃ U : Opens M, p ∈ U ∧ ∃ f : U → F,
      Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f ∧
      ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, E) x),
        inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x w) =
        g.toRiemannianMetric.inner x.val
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) x w) :=
  by sorry

set_option warningAsError false in
theorem exists_local_isometric_embedding_on
    (hn : 5 ≤ Module.finrank ℝ E) (W : Opens M)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
      (fun x : W ↦ TangentSpace 𝓘(ℝ, E) x))
    (p : W) :
    let n := Module.finrank ℝ E
    let F := EuclideanSpace ℝ (Fin (n * (n + 1) / 2))
    ∃ U : Opens W, p ∈ U ∧ ∃ f : U → F,
      Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f ∧
      ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, E) x),
        inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x w) =
        g.toRiemannianMetric.inner x.val
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → W) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → W) x w) :=
  by sorry

end JanetCartanVerification
