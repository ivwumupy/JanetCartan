module

public import JanetCartan.Geometry.IsometricEmbedding.Main

public section

open scoped ContDiff Manifold
open Bundle TopologicalSpace

namespace JanetCartanVerification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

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
  JanetCartan.exists_local_isometric_embedding hn g p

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
  JanetCartan.exists_local_isometric_embedding_on hn W g p

end JanetCartanVerification
