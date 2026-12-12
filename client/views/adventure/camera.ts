// Adventure-map camera (agent: client-adventure). Pure math, no DOM.
// Positions are in tile units: (x, y) is the world point shown at the centre of the view; tile (i, j)
// spans [i, i+1) x [j, j+1). The camera can jump, glide (exponential ease towards a target), follow a
// moving point and be panned; it is always clamped so the map (plus a small margin) fills the view.

export class Camera {
  /** View centre in tiles. */
  x = 0;
  y = 0;
  /** View size in tiles. */
  viewW = 1;
  viewH = 1;
  mapW = 1;
  mapH = 1;
  /** How far (tiles) the view may extend past the map edge. */
  margin = 1.5;
  private glideX = 0;
  private glideY = 0;
  private gliding = false;
  /** Glide rate (1/s): fraction of the remaining distance covered per second is 1 - exp(-rate). */
  glideRate = 7;
  /** Bumped whenever x/y/view size change (cheap change detection for the minimap). */
  version = 0;

  setMap(w: number, h: number): void {
    this.mapW = Math.max(1, w);
    this.mapH = Math.max(1, h);
    this.clamp();
  }

  setView(w: number, h: number): void {
    if (w === this.viewW && h === this.viewH) return;
    this.viewW = Math.max(0.01, w);
    this.viewH = Math.max(0.01, h);
    this.clamp();
    this.version++;
  }

  /** Clamped centre for a desired centre (one axis). */
  static clampAxis(c: number, view: number, map: number, margin: number): number {
    const span = map + 2 * margin;
    if (view >= span) return map / 2;
    const lo = view / 2 - margin;
    const hi = map + margin - view / 2;
    return c < lo ? lo : c > hi ? hi : c;
  }

  clamp(): void {
    const nx = Camera.clampAxis(this.x, this.viewW, this.mapW, this.margin);
    const ny = Camera.clampAxis(this.y, this.viewH, this.mapH, this.margin);
    if (nx !== this.x || ny !== this.y) {
      this.x = nx;
      this.y = ny;
      this.version++;
    }
  }

  /** Centre on a point immediately (cancels a glide). */
  jump(x: number, y: number): void {
    this.gliding = false;
    this.x = x;
    this.y = y;
    this.version++;
    this.clamp();
  }

  /** Glide smoothly to a point; very distant targets are reached with a jump. */
  glide(x: number, y: number, maxGlideScreens = 2.5): void {
    const tx = Camera.clampAxis(x, this.viewW, this.mapW, this.margin);
    const ty = Camera.clampAxis(y, this.viewH, this.mapH, this.margin);
    const dx = (tx - this.x) / this.viewW, dy = (ty - this.y) / this.viewH;
    if (Math.hypot(dx, dy) > maxGlideScreens) {
      this.jump(tx, ty);
      return;
    }
    this.glideX = tx;
    this.glideY = ty;
    this.gliding = true;
  }

  isGliding(): boolean {
    return this.gliding;
  }

  /** Pan by a delta in tiles (cancels a glide). */
  panBy(dx: number, dy: number): void {
    if (dx === 0 && dy === 0) return;
    this.gliding = false;
    this.x += dx;
    this.y += dy;
    this.version++;
    this.clamp();
  }

  /** Pan smoothly by a delta in tiles; consecutive calls accumulate onto the running glide. */
  glideBy(dx: number, dy: number): void {
    if (dx === 0 && dy === 0) return;
    const bx = this.gliding ? this.glideX : this.x;
    const by = this.gliding ? this.glideY : this.y;
    this.glideX = Camera.clampAxis(bx + dx, this.viewW, this.mapW, this.margin);
    this.glideY = Camera.clampAxis(by + dy, this.viewH, this.mapH, this.margin);
    this.gliding = true;
  }

  /** Advance the glide by dt seconds. Returns true if the camera moved. */
  update(dt: number): boolean {
    if (!this.gliding) return false;
    const k = 1 - Math.exp(-this.glideRate * Math.max(0, dt));
    const nx = this.x + (this.glideX - this.x) * k;
    const ny = this.y + (this.glideY - this.y) * k;
    if (Math.abs(this.glideX - nx) < 0.004 && Math.abs(this.glideY - ny) < 0.004) {
      this.x = this.glideX;
      this.y = this.glideY;
      this.gliding = false;
    } else {
      this.x = nx;
      this.y = ny;
    }
    this.version++;
    this.clamp();
    return true;
  }

  /** Follow a moving point: ease towards it without a hard snap (used while own heroes walk). */
  follow(x: number, y: number, dt: number, rate = 5): void {
    const tx = Camera.clampAxis(x, this.viewW, this.mapW, this.margin);
    const ty = Camera.clampAxis(y, this.viewH, this.mapH, this.margin);
    const k = 1 - Math.exp(-rate * Math.max(0, dt));
    const nx = this.x + (tx - this.x) * k;
    const ny = this.y + (ty - this.y) * k;
    this.gliding = false;
    if (nx !== this.x || ny !== this.y) {
      this.x = nx;
      this.y = ny;
      this.version++;
    }
  }

  /** True if the tile rect [x0,x1] x [y0,y1] (inclusive) is fully inside the view shrunk by `inset` tiles. */
  contains(x0: number, y0: number, x1: number, y1: number, inset = 0): boolean {
    const l = this.x - this.viewW / 2 + inset, r = this.x + this.viewW / 2 - inset;
    const t = this.y - this.viewH / 2 + inset, b = this.y + this.viewH / 2 - inset;
    return x0 >= l && x1 + 1 <= r && y0 >= t && y1 + 1 <= b;
  }
}
