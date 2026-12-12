# A polygonal proof of the diagonal corner inequality

[Lean theorem](../FourEqualAreas/Corner.lean) · [Edge estimate](../FourEqualAreas/CornerEdge.lean) · [Integral estimate](../FourEqualAreas/CornerPotential.lean)

This gives a direct proof of the chain inequality needed on page 2 of the draft. It avoids convexification, the mixed-area inequality and the periodic Wirtinger inequality.

Take a finite path from the horizontal axis to a point $(x,y)$ and a second from the vertical axis to the same point. Every vertex is in the nonnegative quadrant and satisfies $X+Y\le x+y$, with $x+y>0$. Express the second path in swapped coordinates. It now starts on the horizontal axis and ends at $(y,x)$.

Let $p$ be the sum of path lengths and $A$ the sum of their signed shoelace areas in these coordinates. For any $0\le a\le A$, Lean proves

$$p-\frac{x+y}{\sqrt2}\ge 2\sqrt{va}.$$

The paths can reverse direction, cross, or contain zero-length edges. Applying this result to a region still requires exhibiting such paths and comparing their lengths and shoelace areas to the boundary length and area of that region.

## Normalize the reach

Write $r=1/(2\sqrt v)$, $c=1/\sqrt2$, $t=r\sin(\pi/12)$. Scale all coordinates by $k=2t/(x+y)$. In the next two sections coordinates are scaled, so $X+Y\le 2t$ at every vertex. Write

$$g(s)=\sqrt{r^2-s^2},\qquad G(s)=\int_0^s g(w)\,dw.$$

## Bound a single edge

On an oriented segment the vector $(-Y,g(Y))$ has norm $r$. Cauchy–Schwarz gives

$$r\,d\ell\ge -Y\,dX+g(Y)\,dY.$$

From $(X_0,Y_0)$ to $(X_1,Y_1)$, the right side integrates to

$$G(Y_1)-G(Y_0)-\frac{X_1Y_1-X_0Y_0}{2}+\frac{X_0Y_1-Y_0X_1}{2}.$$

The first two differences telescope. The last term is the signed shoelace contribution. Summing on the two paths with scaled endpoints $(u,w)=(kx,ky)$ and $(w,u)$ gives

$$rkp\ge k^2 A+G(u)+G(w)-uw.$$

## Minimize the endpoint contribution

On $[0,2t]$ we have $s\le g(s)$, so $g(s)+s$ is increasing. The primitive $G(s)+s^2/2$ lies above its tangent at $t$. Applying that tangent bound at $u,w$ with $u+w=2t$ yields

$$G(u)+G(w)-uw\ge 2G(t)-t^2=\frac14+2rct.$$

The last identity is the same half-cap integral used in the construction.

## Undo the scaling

Combining and using $2t=k(x+y)$ gives

$$rk\big(p-c(x+y)\big)\ge k^2a+\frac14\ge k\sqrt a.$$

Divide by $rk>0$ and use $1/r=2\sqrt v$. This proves the stated inequality.
