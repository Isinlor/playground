import { describe, expect, it } from 'vitest';
import { TestClient, startTestServer, uniqueName } from './helpers';

describe('smoke', () => {
  it('registers and gets state', async () => {
    const srv = await startTestServer();
    try {
      const c = await TestClient.connect(srv.url);
      const auth = await c.register(uniqueName('smk'));
      await new Promise((r) => setTimeout(r, 300));
      for (const m of c.pending) console.log(JSON.stringify(m).slice(0, 400));
      expect(auth.playerId).toBeTruthy();
      await c.close();
    } finally {
      await srv.close();
    }
  });
});
