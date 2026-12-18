# A linear lower bound for spherical cap covering density

Let $d\ge 4$ be an integer, let $0<\theta<\pi/2$, and put $a=\cos\theta$.
Write $\sigma$ for probability surface measure on the Euclidean unit sphere
$S^{d-1}$ and $s_d(\theta)$ for the measure of $\{u:x\cdot u\ge a\}$
for any unit vector $x$.

**Theorem.** If the caps with centers $x_1,\ldots,x_m$ cover the sphere, then
$$
 m s_d(\theta)\ \ge \frac{a(d-3)(d+2)}{2e(d-1)(2+a^{-2})}
 \ \ge\ \frac{a}{6e(2+a^{-2})}\,d .
$$
In particular the answer is yes for every fixed angle in the question.

The argument uses conical coordinates to spread the cost of representing a
direction among the centers. A cubic vector field controls a second moment of
these coordinates. A continuous weight near the rim of a cap then converts
that control into an area bound.

## 1. Conical coordinates

Discard repeated centers, which can only decrease the density. Let
$P=\operatorname{conv}\{x_i:1\le i\le m\}$. Every unit $v$ satisfies
$\max_i v\cdot x_i\ge a$, so $P$ contains the closed ball of radius $a$
about the origin. Indeed, if $y$ in that ball were outside $P$, a nearest
point $p$ in $P$ would give $v=(y-p)/|y-p|$ with
$v\cdot x_i\le v\cdot p<v\cdot y\le a$ by differentiating the squared
distance along the segments from $p$ to $x_i$.

Subdivide each facet of $P$ into simplices with vertices from that facet
and disjoint relative interiors. We recall the elementary construction.
In a full dimensional polytope in its affine space each boundary point is
in a facet. In fact a supporting functional at the point is maximized on
the convex hull of its maximizing vertices. If that face has codimension
at least two, perturb the functional by one constant on this face and
linearly independent of the first in its linear part. Choose the sign so
some other vertex gains relative to the face. Stop at the first tie with
an additional vertex. This increases the dimension of the maximizing face
and keeps it proper. Iteration gives a facet. There are only finitely many
facets since their hyperplanes are spanned by vertices. Supporting planes
at boundary points follow, for example, by taking limits of the nearest
point separation above from exterior points. The facet half-spaces cut
out the polytope, since a segment from an interior point to an exterior
point exits through a facet and thereafter violates its inequality.

For the subdivision, induct on dimension starting with points. Choose a
vertex and join it to the subdivisions of all facets omitting it. Each ray
from that vertex meeting the polytope beyond the vertex has a last point
where some facet inequality initially strict becomes tight, by boundedness
and the half-space description. This proves coverage. A point interior to
a resulting simplex has its ray endpoint in the relative interior of its
opposite simplex, giving disjoint interiors. This construction works within
each facet of $P$ independently.

Take cones from zero over the resulting $(d-1)$-simplices. Their interiors
are disjoint and they cover space by uniqueness of the radial boundary point
of $P$. Cone boundaries on the sphere have measure zero. In any one such
cone $C$, the generators $x_i$ indexed by its vertex set $I$ form a basis,
since they are affinely independent in a hyperplane $v\cdot x=h$ with
$|v|=1$ and $h\ge a>0$. Use the linear coordinates
$$
 y=\sum_{i\in I}t_i(y)x_i,
 \qquad t_i(y)\ge0\quad(y\in C).
$$
Put $t_i=0$ for absent indices. On boundaries use the first applicable cone
in any fixed ordering for the global functions. Within each cone use its
own linear formulas up to the boundary. For $u\in C\cap S^{d-1}$ let
$r_i(u)=x_i\cdot u$. Taking scalar products with $v$ and $u$ gives
$$
  \sum_i t_i(u)=\frac{v\cdot u}{h}\le a^{-1},
  \qquad \sum_i t_i(u)r_i(u)=1. \tag{1}
$$

## 2. An exact second moment

On $C$ define the homogeneous cubic vector field
$$
 V(y)=\sum_{i\in I}t_i(y)^2(x_i\cdot y)x_i .
$$
Since $D_{x_i}t_i=1$ and $|x_i|=1$,
$$
 \operatorname{div} V(y)
 =\sum_{i\in I}\bigl(2t_i(y)(x_i\cdot y)+t_i(y)^2\bigr)
 =2|y|^2+\sum_{i\in I}t_i(y)^2.
$$
On the flat side $t_j=0$, the term indexed by $j$ vanishes and each other
generator is tangent to that side. Thus the flux through every flat side is
zero, independently on each cone. Apply the divergence theorem to $C$
intersected with the unit ball, a bounded domain with piecewise smooth
boundary. The outer normal on the spherical part is $u$, so its flux density
is $\sum_i t_i(u)^2r_i(u)^2$. The volume integral in polar coordinates has
radial factor $\int_0^1 \rho^{d+1}\,d\rho=1/(d+2)$.
Summing over cones and dividing by the area of the whole sphere gives
$$
 (d+2)\int\sum_i t_i^2r_i^2\,d\sigma
 =2+\int\sum_i t_i^2\,d\sigma\le 2+a^{-2}. \tag{2}
$$
The inequality uses nonnegativity and (1). All the functions integrated
here are bounded and piecewise continuous.

## 3. From the moment to a weighted count

For $z\in\mathbb R$ set $z_+=\max(0,z)$. For any $\lambda>0$ define
$H(r)=(1+\lambda(r-a))_+$. The scalar inequality
$$
 r_+ H(r)\ge r+\lambda a(r-a) \tag{3}
$$
holds for all $r$. For $r<0$ the right side is negative. For $r\ge0$,
replacing $H$ by the affine expression gives a surplus $\lambda(r-a)^2$.
Multiplying (3) by $t_i$ and summing in (1) yields
$$
 \sum_i t_i(r_i)_+H(r_i)
 \ge 1+\lambda a\left(1-a\sum_i t_i\right)\ge 1.
$$
Write $K=(d+2)/(2+a^{-2})$. Expanding the squares
$(H(r_i)-K t_i(r_i)_+)^2$ shows that
$$
 2K\le \sum_i H(r_i)^2 + K^2\sum_i t_i^2r_i^2.
$$
Integrating and using (2) gives
$$
 \int \sum_i H(r_i)^2\,d\sigma\ge K. \tag{4}
$$

## 4. Cost of the weight at a single center

Use $\lambda=(d-3)a/(1-a^2)$. For a fixed center, the scalar product $r$
has density proportional to $f(r)=(1-r^2)^{(d-3)/2}$ on $(-1,1)$.
Indeed in the parametrization $(r,\sqrt{1-r^2}\,w)$, $w\in S^{d-2}$,
the meridian length factor is $(1-r^2)^{-1/2}$ and the other $d-2$
length factors are $\sqrt{1-r^2}$.

The derivative of $\log f$ at $a$ is $-\lambda$ and the second derivative
at $r$ is $-(d-3)(1+r^2)/(1-r^2)^2<0$. The tangent line therefore gives
$f(r)\le f(a)\exp(-\lambda(r-a))$. Substituting $z=\lambda(r-a)$
and using that the weight vanishes for $z\le-1$ gives
$$
 \int_{-1}^1 H(r)^2 f(r)\,dr
 \le \frac{f(a)}{\lambda}\int_{-1}^{\lambda(1-a)}(1+z)^2e^{-z}\,dz
 \le\frac{2e f(a)}{\lambda}.
$$
Here $-(z^2+4z+5)e^{-z}$ is an antiderivative which is $-2e$ at $-1$
and is everywhere negative. On the other hand
$$
 \int_a^1 f(r)\,dr\ge\int_a^1 r f(r)\,dr
 =\frac{(1-a^2)f(a)}{d-1}.
$$
Dividing these estimates cancels the density normalization and proves
$$
 \int H(r_i)^2\,d\sigma\le
 \frac{2e(d-1)}{(d-3)a}\,s_d(\theta).
$$
Sum this over all centers and use (4). The first claimed bound follows.
The second uses $(d-3)/(d-1)\ge 1/3$ and $d+2\ge d$. $\square$
